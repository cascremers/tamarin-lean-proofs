# Tamarin case studies and proofs in Lean

This repository contains the protocol models and Lean proofs for the Tamarin case studies. The [Tamarin Lean library](https://github.com/cascremers/tamarin-lean) is a separate dependency.

The upstream sources for 19 case studies specify no licence, so this repository omits their Tamarin models and the Lean files that embed them. Run [`python3 fetch_models.py`](fetch_models.py) from the repository root to retrieve all external models and generate the corresponding Lean files. To download individual studies, see [Fetch external models](#fetch-external-models).

The [proof index](proofs/index.tsv) records one theorem per lemma and configuration. Paths in the index start in this directory. [How the proofs are organised](proofs/README.md#how-the-proofs-are-organised) shows how to find the implementation behind each theorem. The [corpus guide](corpus/README.md) explains how to identify variants. [The summary](results/summary.tsv) groups current results by validation, trust and conclusion.

For models developed in this repository, see [new-models/](new-models/), their [Lean proofs](proofs/NewModels/) and [results](results/new-models/). The optional `NewModels` target checks these studies separately from the frozen proof index.

For the Diffie–Hellman version of NAXOS, start with the source model or open the [NAXOS proof directory](proofs/Distribution/examples/ake/dh/NAXOS_eCK/).

| Purpose | File |
|---|---|
| Read the protocol and its security property | [Tamarin model](corpus/distribution/examples/ake/dh/NAXOS_eCK.spthy) |
| Check how the model is represented in Lean | [Theory](proofs/Distribution/examples/ake/dh/NAXOS_eCK/Theory.lean) |
| Follow the Lean argument | [Proof implementation](proofs/Distribution/examples/ake/dh/NAXOS_eCK/Proofs.lean) |
| Relate the proof to trace semantics | [Correspondence](proofs/Distribution/examples/ake/dh/NAXOS_eCK/Correspondence.lean) |
| Recheck the individual result | [Public theorem](proofs/Distribution/examples/ake/dh/NAXOS_eCK/Theorems/eCK_key_secrecy.lean) |

## Citing the paper

If you use these case studies or proofs, please cite the accompanying paper.

[**Formal Semantics for the Tamarin Prover's Language in Lean, enabling Effective Proof Methods and Tamarin Proof Certification**](https://eprint.iacr.org/2026/3385)\
Cas Cremers, Kevin Milner, Théophile Wallez. Cryptology ePrint Archive, 2026/3385.

[CITATION.cff](CITATION.cff) provides the citation metadata. For reproducibility, also record the commit of the proof collection you used.

## Get the collection

Clone [cascremers/tamarin-lean-proofs](https://github.com/cascremers/tamarin-lean-proofs) from GitHub.

```sh
git clone https://github.com/cascremers/tamarin-lean-proofs.git
cd tamarin-lean-proofs
```

If you have the archive, unpack it and enter `tamarin-lean-proofs/` instead. Run the following commands from the directory containing `setup.sh`.

## Verify the archived files offline

Run `python3 check.py` with Python 3.10 or later. It checks the paths and frozen [statement hashes](results/statements.tsv) in the index, compares the default Lake targets with the index and verifies the [summary counts](results/summary.tsv). It verifies the [embedded source registrations](proofs/README.md#embedded-sources-and-incremental-builds) and follows each public theorem to its implementation and checks the names used in the axiom check. Finally it verifies the [replay digests](results/replay.tsv) and hashes the [archived fixtures](results/proof-fixtures.tsv) and [input files](results/fixture-sources.tsv).

This offline check uses the standard library and runs before setup. It checks every external file present and reports missing files. For an absent replay input it uses the recorded model hash. To verify the model itself, fetch it as described below. To check a proof in Lean, follow [Recheck a result](#recheck-a-result).

## Fetch external models

For 19 case studies the upstream source states no licence. The collection omits their Tamarin inputs and the Lean files that embed them. To build one of these studies, use Python 3.10 or later and curl. For example, to prepare Bluetooth LE pairing, run

```sh
python3 fetch_models.py --list
python3 fetch_models.py ble-sc-pairing
```

The [optimized iMessage PQ3 model](corpus/external/imessage-pq3-optimized/README.md) for the certificate experiment is also available through this script. It carries an MIT licence. Run `python3 fetch_models.py imessage-pq3-optimized` to retrieve it separately from the original PQ3 model.

Use the directory name under `corpus/external/`. You can give several names. Before a full build, run `python3 fetch_models.py` without arguments. The tutorial below needs no external models.

The [manifest](external-models.tsv) pins each download to an upstream commit. The script checks SHA-256 hashes before writing inputs and generated Lean modules. It reuses matching files and stops on a mismatch. Move any modified file aside before retrying. Run `python3 fetch_models.py --check` to verify all outputs offline. The files are ignored by Git and remain subject to the upstream terms.

If a checkout update changes a generated Lean header, an older local `.lean` file can fail this check even when its model still matches. Move the reported generated file aside and rerun `python3 fetch_models.py` for that case. The script combines the local model with its tracked `.lean.in` template. Keep the model itself unchanged.

## Recheck a result

Install Git and [elan](https://github.com/leanprover/elan). In a standalone checkout, `./setup.sh` fetches the pinned library into `.method/` and checks its contents. You need read access to the library for the first fetch. If you have a local copy, see [Use independent checkouts](#use-independent-checkouts).

For example, to check the `Client_auth` lemma of the tutorial theory, run

```sh
./setup.sh
cd proofs
lake build Distribution/examples/Tutorial/Theorems/Client_auth.lean
```

[Check the exact theorem and axioms](proofs/README.md) before relying on a result. In `proofs/`, a bare `lake build` runs the default `TamarinProofs` target, which checks all indexed proofs. Several 5G proofs need tens of GB of RAM and can take over an hour each. The [original models](new-models/) and [test libraries](proofs/README.md#directory-guide) have separate build targets.

## Use independent checkouts

The [commit pin](method.rev) selects a revision of `https://github.com/cascremers/tamarin-lean.git`. The [tree pin](method.tree) verifies the files in a checkout or an unpacked archive, including any local changes. Setup ignores Lake build products and Python caches.

* For the combined archive, leave `tamarin-lean/` and `tamarin-lean-proofs/` side by side. Setup links the sibling library without fetching it.
* For an existing library elsewhere, run `./setup.sh /path/to/tamarin-lean`. Its files must match the pinned tree.
* To fetch from a mirror or use SSH, set `TAMARIN_LEAN_URL` before the first setup. For example, run `TAMARIN_LEAN_URL=git@github.com:cascremers/tamarin-lean.git ./setup.sh`. Setting the URL or `TAMARIN_LEAN_REV` selects a fetch even when there is a sibling directory. The tree check still applies.

Rerunning `./setup.sh` verifies the existing `.method` without fetching the library again. If it points to a different revision, move it aside before switching sources. Setup leaves existing files in place on a mismatch. If a sibling checkout has a different revision, run `TAMARIN_LEAN_URL=https://github.com/cascremers/tamarin-lean.git ./setup.sh` to fetch the pinned commit separately. Lake may still need network access for the Lean toolchain and the external packages used by the selected proof.

## Other builds

| Directory | Command | Coverage |
|---|---|---|
| `direct-build/` | `lake build` | Four examples with just Lean and the base Tamarin package |
| `proofs/` | `lake build Distribution.manual.code.example.ManualExampleProofs` | Historical DyLean proof |
| `proofs/` | `lake build External.tls13_draft21.proofs.uniqueness.Proofs` | Draft 21 uniqueness proofs, after fetching `tls13-draft21` |
| `certificates/` | `lake build TamarinTests certcheck` then `.lake/build/bin/certcheck theory Artificial` | Certificate examples, JSON fixtures and a small registry, without DyLean |
| `algebra-replay/` | `lake build` | DyLean replay with algebraic normalization |
| `proofs/` | `lake build NewModels` | All [original models](new-models/), including [AES-GCM GHASH](new-models/AES-GCM-GHASH/README.md#recheck) |

To check the whole direct subset, run the following in `direct-build/` after setup and fetching all external models. [Targets.lean](direct-build/Targets.lean) scans the actual imports of indexed theorems and their implementations. It currently selects 830. Lake reads the original sources and compatibility imports in place. The build does not fetch DyLean or tamarin-algebra.

```sh
lake build
lean --run Targets.lean > .lake/direct-targets
xargs -n 100 lake build < .lake/direct-targets
```

The [proof index](proofs/index.tsv) and [signed statement inventory](results/statements.tsv) cover 10,528 results, including 443 for [TLS 1.3 draft 21](corpus/external/tls13-draft21/README.md).

Only [5G EAP-TLS replay](proofs/External/_5g_eap_tls/pk_ausf_source/ReplaySetup.lean) retains the historical algebra import in the main study package. The `proofs/` package therefore still fetches tamarin-algebra. Of 567 indexed proofs that originally loaded it, 562 have been checked with the import removed. The [five largest certificates](proofs/README.md#large-5g-eap-tls-certificates) still need that check. The full certificate checker is confined to the separate certificate project.

Original contributions by Cas Cremers, Kevin Milner, and Théophile Wallez are under [CC BY 4.0](LICENSE). Third-party inputs retain their original terms. Consult the corresponding case descriptors and notices.
