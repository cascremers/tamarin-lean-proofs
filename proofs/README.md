# Recheck a proof

For a case with no stated licence, [fetch its model](../README.md#fetch-external-models) from the study project root first. Before building all proofs, run `python3 fetch_models.py` there.

Install [Git](https://git-scm.com/install/) and [elan](https://github.com/leanprover/elan#installation). Reopen your terminal. Elan fetches [the pinned Lean toolchain](lean-toolchain), including Lake, on first use.

From the [study project root](../README.md), run the following commands. Setup fetches the pinned [Tamarin Lean library](https://github.com/cascremers/tamarin-lean) or verifies a [local copy](../README.md#use-independent-checkouts).

```sh
./setup.sh
cd proofs
lake build TamarinProofs/Distribution/examples/Tutorial/Client_auth.lean
```

To recheck any other result, find its theory, flags and lemma in [index.tsv](index.tsv). Pass the path from the `proof` column to `lake build`. Omit the leading `proofs/` because you are already in that directory. Lean checks the theorem and its imports. The `implementation` column points to the file containing the proof.

To check which axioms the result uses, copy the file you passed to `lake build` (the `proof` column) to `Copy.lean` in the `proofs` directory. Append `#print axioms` followed by the full name that appears after `theorem` in that file. For the example above, run

```sh
cp TamarinProofs/Distribution/examples/Tutorial/Client_auth.lean Copy.lean
echo '#print axioms TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds' >> Copy.lean
lake env lean Copy.lean
```

Results marked `native` also trust Lean’s compiler.

## Recheck the DyLean example

To recheck the [worked proof of `Accept_Secret`](../studies/Distribution/manual/code/example/ManualExampleProofs.lean), run this command from `proofs/` after the setup above.

```sh
lake build Distribution.manual.code.example.ManualExampleProofs
```

## Large 5G EAP-TLS certificates

Be aware: A bare `lake build` here rechecks all indexed proofs. The vast majority of them take very little time and memory, but there are exceptions, such as five of the 5G EAP-TLS proofs, which take between 15 and 105 minutes each on an Apple M4 Max, using between 25GB and 60GB of memory.

If memory is limited, build one proof at a time. Parallel checks can use more memory than any single check.
