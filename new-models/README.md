# New models

This directory collects original Tamarin models developed in this repository. Each study directory contains the model and its guide. The corresponding [Lean proofs](../proofs/NewModels/) use underscores in place of hyphens. [Reports and check records](../results/new-models/) retain the model directory names. These studies are outside the [frozen proof index](../proofs/index.tsv).

| Study | Model | Proof | Verification |
| --- | --- | --- | --- |
| [AES-GCM GHASH](AES-GCM-GHASH/) | [Ghash.spthy](AES-GCM-GHASH/Ghash.spthy) | [Proof.lean](../proofs/NewModels/AES_GCM_GHASH/Proof.lean) | [Recheck instructions](AES-GCM-GHASH/README.md#recheck) · [Report](../results/new-models/AES-GCM-GHASH/report.md) · [Check record](../results/new-models/AES-GCM-GHASH/check.txt) |

After running [setup](../setup.sh) at the repository root, run `lake build NewModels` from `proofs/` to check all original models.

For models from the Tamarin distribution and external projects, see the [corpus guide](../corpus/README.md).
