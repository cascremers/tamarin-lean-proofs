"""Verify the frozen study files offline with the Python standard library."""
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re
import sys

from fetch_models import manifest
import proof_inputs

ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "proofs"


def records(name):
    with (ROOT / "results" / name).open(encoding="utf-8") as lines:
        for line in lines:
            if line.strip() and not line.startswith("#"):
                yield line.rstrip("\n").split("\t")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_external():
    missing = {}
    for path, (expected, _) in manifest().items():
        if (ROOT / path).exists():
            require(digest(ROOT / path) == expected, f"external file changed: {path}")
        else:
            missing[path] = expected
    if missing:
        print(f"{len(missing)} external files absent. Using recorded hashes for missing models. "
              "Run python3 fetch_models.py to verify their contents.")
    return missing


def check_correspondence_sample():
    """Check the sample inventory even before external models are fetched."""
    tests = PROOFS / "Tests"
    sample = tests / "Correspondence" / "CorpusSample"
    modules = set()
    sources = set()
    for line in (sample / "modules.tsv").read_text(encoding="utf-8").splitlines():
        if line.startswith("#"):
            continue
        source, module, _ = line.split("\t")
        require(source not in sources and module not in modules, f"duplicate sample entry: {line}")
        sources.add(source)
        modules.add(module)
    files = {path.with_suffix("") if path.suffix == ".in" else path
             for pattern in ("*.lean", "*.lean.in") for path in sample.rglob(pattern)}
    actual = {".".join(path.relative_to(tests).with_suffix("").parts) for path in files}
    require(modules and modules == actual, f"sample inventory mismatch: {modules ^ actual}")
    print(f"Verified {len(modules)} correspondence sample modules")


def check_study_imports(index):
    """Follow each public theorem to the implementation and its axiom check."""
    shared = {p for group in ("Distribution", "External")
              for p in (PROOFS / group).glob("**/SharedResults.lean")}
    shared.update(p for group in ("Distribution", "External")
                  for p in (PROOFS / group).glob("**/SharedResults/*.lean"))
    used = set()
    for row in index.values():
        path = ROOT / row["proof"]
        text = path.read_text()
        require("set_option autoImplicit false" in text.splitlines(), f"implicit parameters in {path}")
        declaration = re.search(r"^theorem (TamarinProofs\.\S+) :", text, re.MULTILINE)
        require(declaration, f"missing theorem in {path}")
        name = declaration[1]
        require(name.endswith("." + row["conclusion"]), f"wrong conclusion in {path}")
        relative = (ROOT / row["implementation"]).relative_to(PROOFS)
        module = ".".join(relative.with_suffix("").parts)
        alias = re.search(r"^  _root_\.(\S+)$", text, re.MULTILINE)
        if alias:
            folder = PROOFS / relative.parent
            result = folder / "SharedResults.lean"
            if result not in shared:
                result = folder / "SharedResults" / relative.name
            shared_module = ".".join(result.relative_to(PROOFS).with_suffix("").parts)
            require(result in shared and f"import {shared_module}" in text.splitlines(),
                    f"wrong shared result import in {path}")
            used.add(result)
            name = alias[1]
            text = result.read_text()
        require(f"import {module}" in text.splitlines(), f"wrong implementation for {path}")
        guard = f"#semantics_holds_axioms {name} via "
        # Index entries use unquoted Lean identifiers, including names starting with digits.
        proofs = [line[len(guard):].replace("«", "").replace("»", "")
                  for line in text.splitlines() if line.startswith(guard)]
        require(proofs == [row["theorem"]], f"wrong axiom check for {path}")
    require(used == shared, "shared result inventory differs")
    print(f"Verified theorem imports and axiom checks including {len(used)} shared modules")


def check_summary(index):
    counts = Counter()
    for (theory, _), row in index.items():
        if row["scope"] == "current":
            collection = "Large" if theory.startswith("corpus-large/") else "Distribution"
            counts[collection, row["validation"], row["trust"], row["conclusion"]] += 1
    with (ROOT / "results/summary.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            group = row["collection"], row["validation"], row["trust"]
            for field, conclusion in (("proved", "holds"), ("refuted", "fails"), ("open", "open")):
                require(counts.pop((*group, conclusion), 0) == int(row[field]),
                        f"wrong {field} count for {group}")
    require(not counts, f"missing summary groups {counts}")


def check_index(missing):
    index = {}
    theorems = set()
    with (ROOT / "proofs/index.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = row["theory"], row["lemma"]
            proof = row["proof"]
            require(key not in index and proof not in theorems, f"duplicate result or proof for {key}")
            index[key] = row
            theorems.add(proof)
            paths = [row["source"], proof, row["implementation"]]
            if row["other_coverage_files"] != "-":
                paths.extend(row["other_coverage_files"].split(","))
            for path in paths:
                require(path in missing or (ROOT / path).is_file(), f"missing {path} for {key}")
    actual = {p.relative_to(ROOT).as_posix() for group in ("Distribution", "External")
              for p in (PROOFS / group).glob("**/Theorems/*.lean")}
    require(theorems and actual == theorems, "theorem tree differs from the index")
    # The default Lake target lists theorem directories, one glob per configuration.
    globs = {".".join((ROOT / path).parent.relative_to(PROOFS).parts) + ".+" for path in theorems}
    library = (PROOFS / "lakefile.toml").read_text().partition('name = "TamarinProofs"')[2]
    targets = re.search(r"globs\s*=\s*\[([^]]*)\]", library)
    require(targets and re.findall(r'"([^"]+)"', targets[1]) == sorted(globs),
            "TamarinProofs build targets differ from the index")
    pending = set(index)
    for theory, lemma, expected, _ in records("statements.tsv"):
        key = theory, lemma
        require(key in pending, f"unexpected or duplicate frozen statement {key}")
        require(index[key]["statement_sha256"] == expected, f"statement digest differs for {key}")
        pending.remove(key)
    require(not pending, f"{len(pending)} results have no frozen statement")
    print(f"Matched {len(index)} index rows to frozen statement hashes and proof paths")
    return index


def check_replays(index, missing):
    inventory = {p for group in ("Distribution", "External")
                 for p in (PROOFS / group).glob("**/Replay/*.lean")}
    seen = set()
    for theory, lemma, status, _, *hashes in records("replay.tsv"):
        if status != "proven":
            continue
        key = theory, lemma
        path = ROOT / index[key]["implementation"]
        require(path in inventory and path not in seen, f"unexpected replay {path}")
        seen.add(path)
        # The replay digest covers the imported theory first, then the proof text.
        text = path.read_bytes()
        model = path.parent.parent / "ReplayModel.lean"
        module = ".".join(model.relative_to(PROOFS).with_suffix("").parts)
        require(f"import {module}".encode() in text.splitlines(), f"wrong theory import in {path}")
        model_hash = missing.get(model.relative_to(ROOT).as_posix()) or digest(model)
        actual = hashlib.sha256(model_hash.encode() + b"\n" + text).hexdigest()
        require(hashes == [actual], f"replay or model changed for {key}")
    require(seen and seen == inventory, "replay inventory differs")
    print(f"Verified {len(seen)} replay digests")


def check_fixtures():
    fixtures = set()
    for path, expected in records("proof-fixtures.tsv"):
        require(path not in fixtures and digest(PROOFS / path) == expected, f"fixture mismatch for {path}")
        fixtures.add(path)
    sources = set()
    for path, source, expected, *_ in records("fixture-sources.tsv"):
        root = PROOFS if source.startswith("Tests/Regression/") else ROOT / "corpus/distribution"
        require(path in fixtures and digest(root / source) == expected, f"source mismatch for {path} and {source}")
        sources.add(source)
    require(sources, "missing fixture sources")
    print(f"Verified {len(fixtures)} archived fixtures and {len(sources)} distinct sources")


if __name__ == "__main__":
    try:
        proof_inputs.update()
        check_fixtures()
        check_correspondence_sample()
        missing = check_external()
        index = check_index(missing)
        check_summary(index)
        check_study_imports(index)
        check_replays(index, missing)
    except (OSError, KeyError, ValueError) as error:
        sys.exit(f"Study check failed: {error}")
