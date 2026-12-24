"""Retrieve pinned external Tamarin models and rebuild their Lean modules."""
import argparse
import hashlib
import io
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parent


def manifest():
    entries = {}
    for line in (ROOT / "external-models.tsv").read_text().splitlines():
        if line.startswith("#"):
            continue
        path, digest, source = line.split("\t")
        if path in entries or not (ROOT / path).resolve().is_relative_to(ROOT):
            raise ValueError(f"duplicate or unsafe output path: {path}")
        if path.endswith(".spthy"):
            if not re.fullmatch(r"https://[^ ]+/[0-9a-f]{40}/[^ ]+", source):
                raise ValueError(f"expected a pinned source for {path}")
        elif not (path.endswith(".lean") and source.endswith(".spthy") and source in entries):
            raise ValueError(f"unknown input for {path}")
        entries[path] = (digest, source)
    return entries


def download(url):
    print(f"Fetching {url}", flush=True)
    return subprocess.check_output(["curl", "--fail", "--silent", "--show-error", "--location",
                                    "--proto", "=https", "--retry", "2", "--max-time", "180", url])


def saml(ex, sp):
    """Reconstruct the conditional input from the two analyzed runs at the same pin."""
    def group(flag, text):
        return f"#ifdef {flag}\n{text.strip()}\n\n#endif\n\n"

    rules, restrictions = ex.split("restriction One_Client:", 1)
    rules = rules.replace("  /* has exactly the trivial AC variant */\n\n", "")
    rules = re.sub(r"\n{3,}", "\n\n", rules)
    agents, sessions = restrictions.split("restriction One_Client_Session:", 1)
    data = rules + group("ONE_AGENT_PER_TYPE", "restriction One_Client:" + agents)
    data += group("ONE_SESSION_PER_AGENT", "restriction One_Client_Session:" + sessions.split("lemma https_typing")[0])
    data += group("NO_CLIENTS", sp[sp.index("restriction No_Client_Sessions:"):sp.index("lemma https_typing")])
    lemmas = re.findall(r'^lemma [^"]*"[^"]*"', ex, re.M)

    def lemmas_for(prefix):
        return "".join(lemma + "\n\n" for lemma in lemmas if lemma.startswith("lemma " + prefix))

    data += lemmas_for("https_typing")
    data += group("INCLUDE_HELPERS", lemmas_for("helper_"))
    data += group("INCLUDE_EXECUTABLE", lemmas_for("executable"))
    data += lemmas_for("sec_") + "end\n"
    header = """/* Corpus input for the signed, no-relay-state, weak-ID model. The rules and
   formulas use the authors’ analyzed spelling. The conditional declarations
   follow their SAML_signed_norelaystate_weakid.spthy at 3f9dd7cb6fd8.
   See the four run selections in ../sources.tsv. */
"""
    return (header + re.sub(r"[ \t]+$", "", data, flags=re.M)).encode()


def materialize(path, source):
    if path.suffix == ".lean":
        body = (ROOT / source).read_bytes().replace(b"\r\n", b"\n")
        if not body.endswith(b"\n"):
            body += b"\n"
        # This replay predates the restoration of spaces in quoted tactic arguments.
        if path.name == "ReplayModel.lean" and "/5g-eap-tls/" in source:
            body = body.replace(rb"!KU\( ", rb"!KU\(")
        return path.with_suffix(".lean.in").read_bytes().replace(b"@@SPTHY@@\n", body)

    data = download(source)
    if source.endswith(".tar.gz"):
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
            return archive.extractfile(path.name).read()
    if path.parent.name == "5g-eap-tls":
        return data.replace(rb"!KU\(", rb"!KU\( ")
    if path.name.endswith("_corpus.spthy"):
        other = source.replace("_executables_analyzed.", "_sp_idp_analyzed.")
        return saml(data.decode(), download(other).decode())
    return data


def prepare(entries, cases, check):
    count = 0
    for name, (digest, source) in entries.items():
        model = name if name.endswith(".spthy") else source
        if cases and model.split("/")[2] not in cases:
            continue
        path = ROOT / name
        exists = path.is_file()
        if check and not exists:
            raise ValueError(f"missing {name}")
        data = path.read_bytes() if exists else materialize(path, source)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch for {name}, leaving it untouched")
        if not exists:
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                out.write(data)
        count += 1
    print(f"Verified {count} file" + ("" if count == 1 else "s"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="case directory names (default: all)")
    parser.add_argument("--list", action="store_true", help="list available cases")
    parser.add_argument("--check", action="store_true", help="verify local files without downloading")
    args = parser.parse_args()
    entries = manifest()
    cases = {name.split("/")[2] for name in entries if name.endswith(".spthy")}
    if args.list:
        print("\n".join(sorted(cases)))
        return
    unknown = set(args.cases) - cases
    if unknown:
        parser.error(f"unknown cases: {', '.join(sorted(unknown))}. Use --list to see available cases.")
    prepare(entries, args.cases, args.check)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as error:
        sys.exit(f"Model retrieval failed: {error}")
