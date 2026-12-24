# Recheck a proof

For a case with no stated licence, [fetch its model](../README.md#fetch-external-models) from the study project root first. Before building all proofs, run `python3 fetch_models.py` there.

Install [Git](https://git-scm.com/install/) and [elan](https://github.com/leanprover/elan#installation). Reopen your terminal. Elan fetches [the pinned Lean toolchain](lean-toolchain), including Lake, on first use.

From the [study project root](../README.md), run the following commands. Setup fetches the pinned [Tamarin Lean library](https://github.com/cascremers/tamarin-lean) or verifies a [local copy](../README.md#use-independent-checkouts).

```sh
./setup.sh
cd proofs
lake build Distribution/examples/Tutorial/Theorems/Client_auth.lean
```

For [original models](../new-models/), run `lake build NewModels` from `proofs/` or follow the individual study’s recheck instructions. These proofs live in [`NewModels/`](NewModels/) and are outside the frozen index.

To recheck an indexed result, find its theory, flags and lemma in [index.tsv](index.tsv). Pass the path from the `proof` column to `lake build`. Omit the leading `proofs/` because you are already in that directory. Lean checks the theorem and its imports. The `implementation` column points to the file containing the proof.

To check which axioms the result uses, copy the file you passed to `lake build` (the `proof` column) to `Copy.lean` in the `proofs` directory. Append `#print axioms` followed by the full name that appears after `theorem` in that file. For the example above, run

```sh
cp Distribution/examples/Tutorial/Theorems/Client_auth.lean Copy.lean
echo '#print axioms TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds' >> Copy.lean
lake env lean Copy.lean
```

Results marked `native` also trust Lean’s compiler.

## Recheck the DyLean example

To recheck the [worked proof of `Accept_Secret`](Distribution/manual/code/example/ManualExampleProofs.lean), run this command from `proofs/` after the setup above.

```sh
lake build Distribution.manual.code.example.ManualExampleProofs
```

## Large 5G EAP-TLS certificates

Be aware: A bare `lake build` here rechecks all indexed proofs. The vast majority of them take very little time and memory, but there are exceptions, such as five of the 5G EAP-TLS proofs, which take between 15 and 105 minutes each on an Apple M4 Max, using between 25GB and 60GB of memory.

If memory is limited, build one proof at a time. Parallel checks can use more memory than any single check.

## How the proofs are organised

The [Lean package](lakefile.toml) exposes one theorem for each indexed lemma and configuration. A single implementation file can establish several results. Each indexed configuration has its own `Theorems/` directory with one entry point per lemma. For configurations with flags, look under `Variants/<name>/Theorems/`.

### Find a proof

In the [proof index](index.tsv), match the `source` path, the `flags` passed to Tamarin with `-D`, and the `lemma` name. Paths in the index are relative to the repository root.

- To **read the proof**, open `implementation` and look for the declaration named in `theorem`.
- To **recheck the result**, build the file in `proof`. Its statement says that the lemma holds in Tamarin’s trace semantics or that its negation holds. Lean checks the imported proofs as well. See [Recheck a proof](#recheck-a-proof) for the commands and the axiom check.

If a model or its Lean representation is missing, [fetch the external model](../README.md#fetch-external-models) first. The retrieval script uses the `.lean.in` templates in this directory to reconstruct the corresponding Lean files.

### Import a theorem

To get the module name from the `proof` column, remove `proofs/` and `.lean` and replace each slash with a dot. For example, you can import the tutorial result as follows.

```lean
import Distribution.examples.Tutorial.Theorems.Client_auth

#check TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds
```

When migrating old imports, look up the new path in the index. The public declaration names still start with `TamarinProofs.`, including `TamarinProofs.Large.` for external studies. The previous intermediate declarations are available only for shared results.

### Client authentication in the tutorial

Consider [`Client_auth` in the tutorial](../corpus/distribution/examples/Tutorial.spthy#L321), with no flags. The lemma states that on every trace, if a client sets up a session key with a server, then the server answered the request or its long-term key was revealed before the client set up the key.

1. [`Distribution/examples/Tutorial/Theory.lean`](Distribution/examples/Tutorial/Theory.lean) embeds the Tamarin theory in Lean.
2. [`Distribution/examples/Tutorial/Proofs.lean`](Distribution/examples/Tutorial/Proofs.lean#L291) proves `Tutorial.client_auth` using DyLean. The proof applies an invariant for the client’s `SessKeyC` action to obtain the two cases above.
3. [`Distribution/examples/Tutorial/Correspondence.lean`](Distribution/examples/Tutorial/Correspondence.lean) establishes the correspondence between the DyLean formulation and Tamarin’s trace semantics.
4. The [public theorem](Distribution/examples/Tutorial/Theorems/Client_auth.lean) applies this equivalence to `Tutorial.client_auth`. The command `#semantics_holds_axioms` checks that the result uses only axioms already used by the implementation or Lean’s standard `propext`, `Classical.choice` and `Quot.sound`.

Other proofs establish the trace property directly or replay a trace found by Tamarin. The public theorem states the result in the same trace semantics in each case.

### Source paths and variants

Start under `Distribution/` for the Tamarin examples and manual, or `External/` for an external case study. Directory names follow the corresponding [corpus](../corpus/) paths, with punctuation converted to underscores and a leading underscore for names that begin with a digit. For example, `corpus/external/tls13-draft21/proofs/uniqueness.spthy` maps to [External/tls13_draft21/proofs/uniqueness/](External/tls13_draft21/proofs/uniqueness/).

For an original model, follow the same naming convention under [NewModels/](NewModels/). For example, [AES-GCM-GHASH](../new-models/AES-GCM-GHASH/) maps to [NewModels/AES_GCM_GHASH/Proof.lean](NewModels/AES_GCM_GHASH/Proof.lean). Run `lake build NewModels.AES_GCM_GHASH.Proof` from this directory to check it. Its [report and check record](../results/new-models/AES-GCM-GHASH/) are separate from the indexed results.

Each study imports its Lean modules directly. A small study typically contains `Theory.lean` and `Proofs.lean`. Larger studies can have several models or proof files. Most public theorems apply the implementation and check its axiom dependencies in the same file. When other proofs import the result or several theories publish it, [shared results](Distribution/examples/jcs18/trace_existence/SharedResults/Dnp3TraceAsduAlivenessProofs.lean) perform that step once.

The [HPagree study](Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/HPagree/) illustrates how `Variants/<name>/` groups the different sets of `-D` flags for one theory. The [case descriptors](../corpus/README.md#case-descriptors) specify the flags. Some proofs apply to several copies or configurations. The index lists the implementing file for each result.

Correspondence and shared results live beside their implementations. When several modules of either kind share a directory, [`Correspondence/`](Distribution/examples/csf26_ac/Shared/Correspondence/) or [`SharedResults/`](Distribution/examples/csf26_ac/Shared/SharedResults/) groups them by the name of the source module.

See the [Bluetooth pairing guide](Distribution/examples/esorics23_bluetooth/README.md) to decode the initiator and responder in each of the 290 BLE and BR/EDR variant names.

The [5G AKA studies](Distribution/examples/ccs18_5G/) use `Shared/` directories for proofs reused by several printed copies of the same theory. Within a case directory the implementation filename describes the proof. The directory already identifies the channel model, property and assumptions. The published theorem paths retain their original names.

For the non-binding channel, [shared proofs](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/) are grouped by [secrecy](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/Secrecy/), [weak agreement](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/WeakAgreement/), [non-injective agreement](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/NoninjectiveAgreement/) and [injective agreement](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/InjectiveAgreement/). The [printed](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/PrintedModels/) and [exported](Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/ExportedModels/) model helpers are separate. Each group keeps its own correspondence and shared result files where needed.

For Noise IK, start in the [original](Distribution/examples/features/noise/secrecy_2_IK/) or [printed](Distribution/examples/features/noise/secrecy_2_IK_proof/) study. Implementation files are grouped by [initiator](Distribution/examples/features/noise/secrecy_2_IK/Initiator/) and [responder](Distribution/examples/features/noise/secrecy_2_IK/Responder/). The public results remain in `Theorems/` for each study. The [replays](Distribution/examples/features/noise/secrecy_2_IK/Replay/) stay with the original study.

Each replay imports its study’s `ReplayModel.lean`. For example, the [tutorial replay](Distribution/examples/Tutorial/Replay/Client_session_key_honest_setup.lean) checks a trace against the [corresponding model](Distribution/examples/Tutorial/ReplayModel.lean). Some direct proofs also use these models.

### Reading generated files and replay results

Some headers credit `spthy2lean`, the converter used to produce archived Lean sources. Lake checks the supplied modules directly. For external studies, [fetch_models.py](../fetch_models.py) fills in the missing source text from the pinned models. The [fixture sources](../results/fixture-sources.tsv) identify the original inputs for archived theories, including cases where Tamarin translated a SAPIC process into rules. In those cases the proof concerns the translated rules.

To distinguish a search result from a Lean result, look up the same theory and lemma in the [replay manifest](../results/replay.tsv) and the [proof index](index.tsv). The replay status records what happened in that run. A timeout gives no verdict. For example, the run for [the automatic sources example](../corpus/distribution/examples/features/auto-sources/running-example/running.spthy) timed out without `--auto-sources`. Its [Lean proof](Distribution/examples/features/auto_sources/running_example/running/Proofs.lean) establishes `nonce_secrecy` using labels and an encryption predicate. Other proofs record when a separate run with different options supplied a trace.

The offline checker hashes file contents, including comments. [Fixture hashes](../results/proof-fixtures.tsv) cover individual Lean files. Each proven replay digest covers the hexadecimal SHA-256 of its model, a newline and the replay module’s bytes, in that order. The [statement hashes](../results/statements.tsv) identify the checked propositions and their kernel dependencies separately.

### Directory guide

| Modules | Purpose |
| --- | --- |
| [`Distribution/`](Distribution/) | Theories grouped by source path. Compare the [DH](Distribution/examples/ake/dh/NAXOS_eCK/Proofs.lean) and [CSF12](Distribution/examples/csf12/NAXOS_eCK/Proofs.lean) NAXOS proofs. Lake builds each module independently so both theories can retain their original namespace. |
| [`Theorems/`](Distribution/examples/Tutorial/Theorems/) | Public trace statements and their proofs or refutations, individually buildable. |
| [`External/`](External/) | Models and proofs for the [external case studies](../corpus/external/). |
| [`NewModels/`](NewModels/) | Proofs for [original models](../new-models/). Run `lake build NewModels` to check them separately from the indexed collection. |
| [`Correspondence.lean`](Distribution/examples/Tutorial/Correspondence.lean) | Per-theory equivalences between the DyLean and trace formulations. |
| [`SharedResults.lean`](Distribution/examples/ake/bilinear/RYY/SharedResults.lean) | Trace results used by other proofs or published for multiple theories. |
| [`Distribution/Shared/`](Distribution/Shared/) | Models, lemmas and invariants shared across distribution studies. |
| [`ProofReuse/`](ProofReuse/) | Source text and commands for rechecking proof fragments across models, grouped by protocol family. |
| [`Tests/Regression/`](Tests/Regression/) | Regression tests for Tamarin syntax, semantics and verdicts, grouped by topic alongside their inputs. |
| [`Tests/Correspondence/`](Tests/Correspondence/) | Separate checks of the correspondence between the two formulations for [selected theories](Tests/Correspondence/CorpusSample/modules.tsv). |

The test libraries use `Tests/` as their source root. Their module names start with `Regression` or `Correspondence`. Run `lake build Regression` from `proofs/` to check the regression cases.

| Regression group | What to look for |
| --- | --- |
| [Trace properties](Tests/Regression/VerdictComparisons/TraceProperties/) and [observational equivalence](Tests/Regression/VerdictComparisons/ObservationalEquivalence/) | Comparisons with Tamarin verdicts, including earlier discrepancies that have since been resolved. The Lean files describe the behaviour under test and the corresponding proof or refutation. |
| [Language examples](Tests/Regression/LanguageExamples/) and [includes](Tests/Regression/Includes/) | Small Tamarin inputs alongside their Lean tests. The nested fragments exercise relative includes. |
| [Syntax](Tests/Regression/Syntax/), [equational theories](Tests/Regression/EquationalTheories/) and [semantics](Tests/Regression/Semantics/) | Focused tests of the language and trace model. |
| [Guide examples](Tests/Regression/GuideExamples/) and [SAPIC](Tests/Regression/SAPIC/) | Worked examples and tests of translated processes. |

#### Reading the regression inputs

The original `.spthy` inputs retain their historical comments. In the verdict comparisons, “first scan” refers to the [original XOR example](Tests/Regression/VerdictComparisons/TraceProperties/ContraXor.lean). “Scan 2” groups follow-up tests of destructors, private symbols and explicit variants. For the two review examples, see the current arguments for [output order](Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffOrderProofs.lean) and [bilinear pairing](Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffBPProofs.lean).

A few numbers survive inside inputs and exact messages from the pinned library. They identify the following behaviours.

| Where the label occurs | Meaning |
| --- | --- |
| [Token](Tests/Regression/LanguageExamples/Token.spthy), §4.1 | A linear token can be consumed only once. |
| [LetShadow](Tests/Regression/LanguageExamples/LetShadow.spthy), §11 item 12, D79 | Sequential bindings can shadow earlier names. |
| [Includes](Tests/Regression/Includes/main.spthy), D83 | Include directives expand only in active branches. |
| [Many actions](Tests/Regression/LanguageExamples/manyActions.spthy), D160 | A large action signature exercises the recursion depth of action decoding. |
| [Trace comparison inputs](Tests/Regression/VerdictComparisons/TraceProperties/), §14 items 34, 35 and 37 | These test destructors, explicit rule variants and equations involving private symbols, respectively. |
| [ContraSubAC](Tests/Regression/VerdictComparisons/TraceProperties/ContraSubAC.spthy), D290 | Strict subterms under associativity and commutativity include proper submultisets. |
| [Verbatim syntax](Tests/Regression/Syntax/VerbatimFeatures.lean), D72 | User functions that share reserved builtin names receive distinct names in the translation. |
| [AC tests](Tests/Regression/EquationalTheories/ACTests.lean) and [well-formedness tests](Tests/Regression/Syntax/WellformednessTests.lean), D14 | The parser’s error text labels unsupported constructs with an earlier version plan. |
| [Correspondence tests](Tests/Correspondence/Basic.lean), D229 | The diagnostic reports whether executable rules agree with their deep representation. |
| [Recorded equation warnings](../results/new-models/AES-GCM-GHASH/check.txt), D143 | The warning flags equations that are not subterm-convergent. |

The default `TamarinProofs` target lists the `Theorems/` directories in [lakefile.toml](lakefile.toml). When adding or moving an indexed theory, update the sorted list of globs and the index together. Run `python3 check.py` from the repository root to verify them.

The focused correspondence tests cover [associative and commutative operators](Tests/Correspondence/AssociativeCommutative/), [Diffie–Hellman](Tests/Correspondence/DiffieHellman/), [natural numbers](Tests/Correspondence/NaturalNumbers/), [the subterm relation](Tests/Correspondence/SubtermRelation/), [multisets](Tests/Correspondence/Multiset/) and [convergent theories](Tests/Correspondence/Convergent/). The [observational equivalence examples](Tests/Correspondence/ObservationalEquivalence.lean) check each side of a bi-system separately. They do not prove equivalence of the two sides.

The [sample index](Tests/Correspondence/CorpusSample/modules.tsv) maps original corpus identifiers to modules under [Distribution](Tests/Correspondence/CorpusSample/Distribution/) and [External](Tests/Correspondence/CorpusSample/External/). Flag combinations use a `Variants/` subdirectory.

Use `lake build Distribution Regression Correspondence` for the distribution and focused tests. Use `lake build CorrespondenceSample` for the separate sample after fetching the external models. See [the full build precautions](#large-5g-eap-tls-certificates) before checking the entire index.

### Finding a shared proof

Start in the study directory for the indexed result. A local `Shared/` directory serves related variants. [Distribution/Shared/](Distribution/Shared/) groups material used across studies. Follow imports into [ProofReuse/](ProofReuse/) to see how another model checks a proof fragment in its own environment.

| Family | Shared mathematical material | How other studies use it |
| --- | --- | --- |
| Chaum | [Minting model](Distribution/Shared/Chaum/Minting.lean) | [Commands](ProofReuse/Chaum/Commands.lean) read the [model and proof](ProofReuse/Chaum/Minting.lean). |
| Card payments | [Issuer](Distribution/examples/fm24_cardpayments/Shared/Issuer/), [terminal](Distribution/examples/fm24_cardpayments/Shared/Terminal/), [authentication](Distribution/examples/fm24_cardpayments/Shared/Authentication/), [key protection](Distribution/examples/fm24_cardpayments/Shared/KeyProtection/), [cryptograms](Distribution/examples/fm24_cardpayments/Shared/Cryptograms/), [transactions](Distribution/examples/fm24_cardpayments/Shared/Transactions/) and [relay](Distribution/examples/fm24_cardpayments/Shared/Relay/) | [Proof commands](ProofReuse/CardPayments/) read the sources needed for each configuration. |
| LAK06 | [Agreement proofs](Distribution/Shared/LAK06/) | [Reuse helpers](ProofReuse/LAK06/) select declarations for the stateful and printed variants. |
| POIDC | [Code flow](Distribution/Shared/POIDC/CodeFlow/), [pairwise login](Distribution/Shared/POIDC/PairwiseLogin/) and [private login](Distribution/Shared/POIDC/PrivateLogin/) | [Login helpers](ProofReuse/POIDC/) adapt the shared proofs to different presentations of the protocol. |
| RFID | [Challenge ordering](Distribution/Shared/RFID/ChallengeOrder.lean) | Studies import the lemma directly. |
| SAPIC | [Feature tests](Distribution/Shared/SAPIC/FeatureTests.lean) and [trace lemmas](Distribution/Shared/SAPIC/TraceLemmas.lean) | Studies import the declarations for reasoning about translated processes. |

The [ProSe AKA helpers](External/Shared/ProSeAKA/) serve both the [control plane](External/_5g_prose_cp_aka_fix2/) and [user plane](External/_5g_prose_up_aka_fix/) studies. The Lean declarations retain the `CorpusLarge.Prose` namespace.

For [TLS 1.3 draft 21](External/tls13_draft21/), start with [model checks](External/tls13_draft21/Shared/ModelChecks/) or follow the imports for the [handshake](External/tls13_draft21/Shared/Handshake/), [key schedule](External/tls13_draft21/Shared/KeySchedule/), [authentication](External/tls13_draft21/Shared/Authentication/), [secrecy](External/tls13_draft21/Shared/Secrecy/) and [resumption](External/tls13_draft21/Shared/Resumption/). These folders group related proofs. Dependencies can cross folders.

### Embedded sources and incremental builds

Some proof commands use `include_str` to read Lean declarations as text and check them in another theory. Lake needs explicit file dependencies for these reads. For modules under [`ProofReuse/`](ProofReuse/), [proof_inputs.py](../proof_inputs.py) derives each library’s `needs` from the paths in the module. For example, [Yahalom/SessionKey.lean](ProofReuse/Yahalom/SessionKey.lean) embeds the [session key proof](Distribution/examples/features/auto_sources/spore/Yahalom/YahalomSessionKeyProofs.lean). A change to that proof invalidates the helper and its [consumer](Distribution/examples/features/auto_sources/spore/Shared/YahalomProofCommands.lean).

After moving a helper or changing the files it reads, run `python3 proof_inputs.py --write` at the repository root and commit the updated Lake configurations. The offline checker verifies both generated sections. The [direct build](../direct-build/lakefile.toml) registers only the helpers its selected proofs use. When a direct proof starts using a new helper, include its module and any imported helpers in `DIRECT` in [proof_inputs.py](../proof_inputs.py) before regenerating. The [target scanner](../direct-build/Targets.lean) checks that those modules are available in that package.

Some readers use exact lines of source text to locate declarations. For example, the [printed DNP3 proof](Distribution/examples/jcs18/ESORICS_symmetric_only/dnp3_proven/Dnp3SymmetricPrintedInvariant.lean) uses two doc comments in the [original proof](Distribution/examples/jcs18/ESORICS_symmetric_only/dnp3/Dnp3SymmDYProofs.lean) as delimiters. The phrase “Bob DyLean” in those lines names the DyLean proof methodology. Preserve those delimiters when editing surrounding prose. The first argument to [SharedProofCommands.check](ProofReuse/Commands.lean) supplies a filename for diagnostics, which can differ from the path that supplies the text.

Keep source readers in [`ProofReuse/`](ProofReuse/), outside the `Distribution.+`, `External.+` and `NewModels.+` library globs and the test libraries. This lets Lake track each reader’s file dependencies during bulk builds. For example, the [printed POIDC proof](Distribution/examples/asiaccs20_POIDC/proofs/PROOF_POIDC/AsiaCCS20POIDCPrintedExecutableProofs.lean) imports the [source of the steps](ProofReuse/POIDC/AsiaCCS/POIDCSteps.lean) and rechecks them in its own theory.

The [command elaborator](ProofReuse/Commands.lean) rechecks selected Lean declarations and the [replay helper](ProofReuse/ReplaySteps.lean) rechecks a sequence of steps. Each calling theory is responsible for its own semantic statement.
