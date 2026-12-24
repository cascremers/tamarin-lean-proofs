# How the proofs are organised

The [proofs package](../proofs/lakefile.toml) exposes one theorem for each indexed lemma and configuration. It imports the [`tamarin-studies` package](lakefile.toml) in this directory, which contains the Lean representations of the theories, the proofs and refutations, and the auxiliary lemmas they share. A single implementation file can establish several results.

## Find a proof

In the [proof index](../proofs/index.tsv), match the `source` path, the `flags` passed to Tamarin with `-D`, and the `lemma` name. Paths in the index are relative to the repository root.

- To **read the proof**, open `implementation` and look for the declaration named in `theorem`.
- To **recheck the result**, build the file in `proof`. Its statement says that the lemma holds in Tamarin’s trace semantics or that its negation holds. Lean checks the imported proofs as well. See [Recheck a proof](../proofs/README.md) for the commands and the axiom check.

If a model or its Lean representation is missing, [fetch the external model](../README.md#fetch-external-models) first. The retrieval script uses the `.lean.in` templates in this directory to reconstruct the corresponding Lean files.

## Client authentication in the tutorial

Consider [`Client_auth` in the tutorial](../corpus/distribution/examples/Tutorial.spthy#L321), with no flags. The lemma states that on every trace, if a client sets up a session key with a server, then the server answered the request or its long-term key was revealed before the client set up the key.

1. [`TamarinTests/Tutorial.lean`](TamarinTests/Tutorial.lean) embeds the Tamarin theory in Lean.
2. [`TamarinTests/TutorialProofs.lean`](TamarinTests/TutorialProofs.lean#L291) proves `Tutorial.client_auth` using DyLean. The proof applies an invariant for the client’s `SessKeyC` action to obtain the two cases above.
3. [`TamarinSemanticsHolds/Theory/TamarinTests/Tutorial.lean`](TamarinSemanticsHolds/Theory/TamarinTests/Tutorial.lean) establishes the correspondence between the DyLean formulation and Tamarin’s trace semantics. [`TamarinSemanticsHolds/TamarinTests/TutorialProofs.lean`](TamarinSemanticsHolds/TamarinTests/TutorialProofs.lean#L9) applies this equivalence to `Tutorial.client_auth` to obtain `Tutorial.Client_auth.holds`.
4. The [public theorem](../proofs/TamarinProofs/Distribution/examples/Tutorial/Client_auth.lean) imports that result and gives it the name `TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds`.

This example needs no external models. From the repository root, run

```sh
./setup.sh
cd proofs
lake build TamarinProofs/Distribution/examples/Tutorial/Client_auth.lean
```

Other proofs establish the trace property directly or replay a trace found by Tamarin. The public theorem states the result in the same trace semantics in each case.

## Directory guide

| Modules | Purpose |
| --- | --- |
| [`Distribution/`](Distribution/) | Theories grouped by source path. Compare the [DH](Distribution/examples/ake/dh/NAXOS_eCK/Proofs.lean) and [CSF12](Distribution/examples/csf12/NAXOS_eCK/Proofs.lean) NAXOS proofs. Lake builds each module independently so both theories can retain their original namespace. |
| [`TamarinTests`](TamarinTests/) and [`TamarinTestsAlt`](TamarinTestsAlt/) through [`TamarinTestsAlt5`](TamarinTestsAlt5/) | Theories from the Tamarin distribution and their proofs. Separate libraries keep theories with the same name from being imported together. |
| [`TamarinTests5G`](TamarinTests5G/) | 5G AKA theories and proofs. Lake builds the modules separately because many theories share the same name. |
| [`TamarinTestsConfig`](TamarinTestsConfig/) | Theories and proofs for particular combinations of `-D` flags. The [case descriptors](../corpus/README.md#case-descriptors) identify the configurations. |
| [`CorpusLarge`](CorpusLarge/) | Models and proofs for the [external case studies](../corpus/external/). |
| [`TamarinTestsTrace`](TamarinTestsTrace/) | Direct proofs about traces in Tamarin’s semantics. |
| [`TamarinCorpus`](TamarinCorpus/) and [`TamarinReplay`](TamarinReplay/) | Each replay imports the Lean representation of its theory from `TamarinCorpus`. The replay module records the trace and checks it in Lean. |
| [`TamarinSemanticsHolds`](TamarinSemanticsHolds/) | Generated modules that express proof results in Tamarin’s trace semantics, as in the tutorial above. |
| [`Tests/Correspondence`](Tests/Correspondence/) | Separate checks of the correspondence between the two formulations for [selected theories](Tests/Correspondence/Sample/modules.tsv). |

The [`Tests/Inputs/`](Tests/Inputs/) directory contains small Tamarin inputs for regression tests, including theories that use `#include`. See also the [regression tests](Tests/Regression/) and [historical import groups](Tests/Imports/). The [shared modules](Shared/) let related studies reuse declarations. The [Lake configuration](lakefile.toml) records the source files they depend on.

A bare `lake build` in `studies/` builds the default targets listed there. To recheck the full indexed collection, [fetch all external models](../README.md#fetch-external-models) and run `lake build` in [`proofs/`](../proofs/README.md#large-5g-eap-tls-certificates).
