# How the proofs are organised

The [proofs package](../proofs/lakefile.toml) exposes one theorem for each indexed lemma and configuration. It imports the [`tamarin-studies` package](lakefile.toml) in this directory, which contains the Lean representations of the theories, the proofs and refutations, and the auxiliary lemmas they share. A single implementation file can establish several results.

## Find a proof

In the [proof index](../proofs/index.tsv), match the `source` path, the `flags` passed to Tamarin with `-D`, and the `lemma` name. Paths in the index are relative to the repository root.

- To **read the proof**, open `implementation` and look for the declaration named in `theorem`.
- To **recheck the result**, build the file in `proof`. Its statement says that the lemma holds in Tamarin’s trace semantics or that its negation holds. Lean checks the imported proofs as well. See [Recheck a proof](../proofs/README.md) for the commands and the axiom check.

If a model or its Lean representation is missing, [fetch the external model](../README.md#fetch-external-models) first. The retrieval script uses the `.lean.in` templates in this directory to reconstruct the corresponding Lean files.

## Client authentication in the tutorial

Consider [`Client_auth` in the tutorial](../corpus/distribution/examples/Tutorial.spthy#L321), with no flags. The lemma states that on every trace, if a client sets up a session key with a server, then the server answered the request or its long-term key was revealed before the client set up the key.

1. [`Distribution/examples/Tutorial/Theory.lean`](Distribution/examples/Tutorial/Theory.lean) embeds the Tamarin theory in Lean.
2. [`Distribution/examples/Tutorial/Proofs.lean`](Distribution/examples/Tutorial/Proofs.lean#L291) proves `Tutorial.client_auth` using DyLean. The proof applies an invariant for the client’s `SessKeyC` action to obtain the two cases above.
3. [`Generated/Correspondence/Distribution/examples/Tutorial/Theory.lean`](Generated/Correspondence/Distribution/examples/Tutorial/Theory.lean) establishes the correspondence between the DyLean formulation and Tamarin’s trace semantics. [`Generated/SemanticResults/Distribution/examples/Tutorial/Proofs.lean`](Generated/SemanticResults/Distribution/examples/Tutorial/Proofs.lean#L9) applies this equivalence to `Tutorial.client_auth` to obtain `Tutorial.Client_auth.holds`.
4. The [public theorem](../proofs/TamarinProofs/Distribution/examples/Tutorial/Client_auth.lean) imports that result and gives it the name `TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds`.

This example needs no external models. From the repository root, run

```sh
./setup.sh
cd proofs
lake build TamarinProofs/Distribution/examples/Tutorial/Client_auth.lean
```

Other proofs establish the trace property directly or replay a trace found by Tamarin. The public theorem states the result in the same trace semantics in each case.

## Source paths and variants

Start under `Distribution/` for the Tamarin examples and manual, or `External/` for an external case study. Directory names follow the corresponding [corpus](../corpus/) paths, with punctuation converted to underscores and a leading underscore for names that begin with a digit. For example, `corpus/external/tls13-draft21/proofs/uniqueness.spthy` maps to [External/tls13_draft21/proofs/uniqueness/](External/tls13_draft21/proofs/uniqueness/).

Each study imports its Lean modules directly. A small study typically contains `Theory.lean` and `Proofs.lean`. Larger studies can have several models or proof files. The generated result for an implementation has the same relative path under [Generated/SemanticResults/](Generated/SemanticResults/). The public wrappers retain their published names, including the `Large` prefix for external studies. Some generated headers record the names of historical generators and their input tables. The current [proof index](../proofs/index.tsv) gives the paths in this collection.

The [HPagree study](Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/HPagree/) illustrates how `Variants/<name>/` groups the different sets of `-D` flags for one theory. The [case descriptors](../corpus/README.md#case-descriptors) specify the flags. Some proofs apply to several copies or configurations. The index lists the implementing file for each result.

The [5G AKA studies](Distribution/examples/ccs18_5G/) use `Shared/` directories for proofs reused by several printed copies of the same theory.

Each replay imports its study’s `ReplayModel.lean`. For example, the [tutorial replay](Distribution/examples/Tutorial/Replay/Client_session_key_honest_setup.lean) checks a trace against the [corresponding model](Distribution/examples/Tutorial/ReplayModel.lean). Some direct proofs also use these models.

## Directory guide

| Modules | Purpose |
| --- | --- |
| [`Distribution/`](Distribution/) | Theories grouped by source path. Compare the [DH](Distribution/examples/ake/dh/NAXOS_eCK/Proofs.lean) and [CSF12](Distribution/examples/csf12/NAXOS_eCK/Proofs.lean) NAXOS proofs. Lake builds each module independently so both theories can retain their original namespace. |
| [`External`](External/) | Models and proofs for the [external case studies](../corpus/external/). |
| [`Generated/Correspondence`](Generated/Correspondence/) | Per-theory equivalences between the DyLean and trace formulations. |
| [`Generated/SemanticResults`](Generated/SemanticResults/) | One module per indexed implementation, stating its results in Tamarin’s trace semantics. |
| [`Tests/Correspondence`](Tests/Correspondence/) | Separate checks of the correspondence between the two formulations for [selected theories](Tests/Correspondence/Sample/modules.tsv). |

The [`Tests/Inputs/`](Tests/Inputs/) directory contains small Tamarin inputs for regression tests, including theories that use `#include`. See also the [regression tests](Tests/Regression/). The test libraries use `Tests/` as their source root so the module names start with `Regression` or `Correspondence`. The [shared modules](Shared/) let related studies reuse declarations. The [Lake configuration](lakefile.toml) records the source files they depend on.

A bare `lake build` in `studies/` builds the distribution, regression tests and focused correspondence checks. Use `lake build CorrespondenceSample` for the separate sample after fetching the external models. To recheck the full indexed collection, [fetch all external models](../README.md#fetch-external-models) and run `lake build` in [`proofs/`](../proofs/README.md#large-5g-eap-tls-certificates).
