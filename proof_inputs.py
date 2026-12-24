"""Generate and verify the Lake dependencies of Lean modules that embed source text."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "proofs"
START = "# BEGIN embedded sources (python3 proof_inputs.py --write)"
END = "# END embedded sources"
# Only these helpers occur in the direct package's import closure.
DIRECT = {"ProofReuse.Commands", "ProofReuse.POIDC.PrivateEncryption", "ProofReuse.POIDC.PrivateLogin"}


def modules():
    for path in sorted((PROOFS / "ProofReuse").rglob("*.lean")):
        yield ".".join(path.relative_to(PROOFS).with_suffix("").parts), path
    for folder in ("Distribution", "External", "NewModels", "Tests"):
        for path in (PROOFS / folder).rglob("*.lean"):
            if b"include_str" in path.read_bytes():
                raise ValueError(f"{path}: move embedded sources to proofs/ProofReuse/")


def sources(path):
    groups = defaultdict(set)
    for name in re.findall(rb'\binclude_str\s+"([^"]+)"', path.read_bytes()):
        source = (path.parent / name.decode()).resolve()
        if not source.is_file() or not source.is_relative_to(PROOFS):
            raise ValueError(f"{path}: missing or invalid input {source}")
        groups[source.parent.relative_to(PROOFS)].add(source.name)
    return groups


def registration(module, groups, direct=False):
    """Keep inputs local to one library so a change only invalidates its consumers."""
    target = module.replace(".", "_")
    lines = []
    needs = []
    for i, (folder, names) in enumerate(sorted(groups.items()), 1):
        key = f"{target}_input{i}"
        needs.append(key)
        single = len(names) == 1
        path = folder / next(iter(names)) if single else folder
        if direct:
            path = Path("../proofs") / path
        lines.extend(["[[input_file]]" if single else "[[input_dir]]",
                      f'name = "{key}"', f'path = "{path.as_posix()}"', "text = true"])
        if not single:
            lines.append("filter = { fileName = " + json.dumps(sorted(names)) + " }")
        lines.append("")
    lines.extend(["[[lean_lib]]", f'name = "{target}"'])
    if direct:
        lines.append('srcDir = "../proofs"')
    lines.append(f'roots = ["{module}"]')
    if needs:
        lines.append("needs = " + json.dumps(needs))
    return "\n".join(lines)


def update_config(config, entries, write):
    text = config.read_text()
    if text.count(START) != 1 or text.count(END) != 1 or text.index(START) >= text.index(END):
        raise ValueError(f"invalid generated section in {config}")
    before, _, rest = text.partition(START)
    after = rest.partition(END)[2]
    if re.search(r'"ProofReuse(?:\.|")', before + after):
        raise ValueError(f"{config}: ProofReuse libraries belong in the generated section")
    block = "\n\n".join(entries)
    expected = f"{before}{START}\n{block}\n{END}{after}"
    if text != expected:
        if not write:
            raise ValueError(f"stale inputs in {config}, run python3 proof_inputs.py --write")
        config.write_text(expected)


def update(write=False):
    readers = {module: sources(path) for module, path in modules()}
    if not DIRECT <= readers.keys():
        raise ValueError(f"missing direct modules: {DIRECT - readers.keys()}")
    main = [registration(module, groups) for module, groups in readers.items()]
    direct = [registration(module, readers[module], direct=True) for module in sorted(DIRECT)]
    update_config(PROOFS / "lakefile.toml", main, write)
    update_config(ROOT / "direct-build/lakefile.toml", direct, write)
    print(f"Verified {sum(map(bool, readers.values()))} source readers and {len(direct)} direct helpers")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated Lake configuration")
    update(parser.parse_args().write)
