"""Verify the frozen study files offline with the Python standard library."""
import csv
import hashlib
from pathlib import Path
import sys

from fetch_models import manifest

ROOT = Path(__file__).resolve().parent
STUDIES = ROOT / "studies"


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


def check_study_imports(index):
    """Check both import edges of each published result without running Lean."""
    generated = STUDIES / "Generated/SemanticResults"
    checked = set()
    for row in index.values():
        relative = (ROOT / row["implementation"]).relative_to(STUDIES)
        module = ".".join(relative.with_suffix("").parts)
        result = generated / relative
        if result not in checked:
            require(f"import {module}".encode() in result.read_bytes().splitlines(),
                    f"wrong implementation import in {result}")
            checked.add(result)
        wrapper = ROOT / row["proof"]
        require(f"import Generated.SemanticResults.{module}".encode() in wrapper.read_bytes().splitlines(),
                f"wrong result import in {wrapper}")
    require(checked == set(generated.rglob("*.lean")), "semantic result inventory differs")
    print(f"Verified imports through {len(checked)} semantic result modules")


def check_index(missing):
    index = {}
    wrappers = set()
    with (ROOT / "proofs/index.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = row["theory"], row["lemma"]
            proof = row["proof"]
            require(key not in index and proof not in wrappers, f"duplicate result or proof for {key}")
            index[key] = row
            wrappers.add(proof)
            paths = [row["source"], proof, row["implementation"]]
            if row["other_coverage_files"] != "-":
                paths.extend(row["other_coverage_files"].split(","))
            for path in paths:
                require(path in missing or (ROOT / path).is_file(), f"missing {path} for {key}")
    actual = {f.relative_to(ROOT).as_posix() for f in (ROOT / "proofs/TamarinProofs").rglob("*.lean")}
    require(wrappers and actual == wrappers, "wrapper tree differs from the index")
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
                 for p in (STUDIES / group).glob("**/Replay/*.lean")}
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
        module = ".".join(model.relative_to(STUDIES).with_suffix("").parts)
        require(f"import {module}".encode() in text.splitlines(), f"wrong theory import in {path}")
        model_hash = missing.get(model.relative_to(ROOT).as_posix()) or digest(model)
        actual = hashlib.sha256(model_hash.encode() + b"\n" + text).hexdigest()
        require(hashes == [actual], f"replay or model changed for {key}")
    require(seen and seen == inventory, "replay inventory differs")
    print(f"Verified {len(seen)} replay digests")


def check_fixtures():
    fixtures = set()
    for path, expected in records("proof-fixtures.tsv"):
        require(path not in fixtures and digest(STUDIES / path) == expected, f"fixture mismatch for {path}")
        fixtures.add(path)
    sources = set()
    for path, source, expected, *_ in records("fixture-sources.tsv"):
        root = STUDIES if source.startswith("Tests/Inputs/") else ROOT / "corpus/distribution"
        require(path in fixtures and digest(root / source) == expected, f"source mismatch for {path} and {source}")
        sources.add(source)
    require(sources, "missing fixture sources")
    print(f"Verified {len(fixtures)} archived fixtures and {len(sources)} distinct sources")


if __name__ == "__main__":
    try:
        check_fixtures()
        missing = check_external()
        index = check_index(missing)
        check_study_imports(index)
        check_replays(index, missing)
    except (OSError, KeyError, ValueError) as error:
        sys.exit(f"Study check failed: {error}")
