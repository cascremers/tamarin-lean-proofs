# Corpus

[Distribution](distribution/) contains Tamarin examples and manual theories at the [pinned revision](distribution/REVISION). [External](external/) contains external case studies from public sources.

Each `case.toml` gives the upstream source, licence information and input hashes. For cases marked `none stated`, [fetch the model](../README.md#fetch-external-models) before building. The [manifest](../external-models.tsv) lists the download URLs and the input to each Lean template. The script extracts the compressed Draft 21 theory and reconstructs the [conditional SAML input](external/saml-sso/README.md#saml-run-settings) from the authors’ executability and SP–IdP runs at the same revision.

The proof index uses the [original iMessage PQ3 model](external/imessage-pq3/model.spthy). The separate certificate experiment uses the [optimized model](external/imessage-pq3-optimized/README.md), marked `fetch = true` in its descriptor.

[New equational theories](equational-theories/) contains additional studies outside the frozen proof index. The [GHASH study](equational-theories/AES-GCM-GHASH/README.md#recheck) keeps its model, equations, Lean proof and check record together. Its recheck instructions are independent of the indexed configurations below.

Five saved proofs restore spaces inside quoted tactic arguments that the proof printer removed.
In [Noise](distribution/examples/features/noise/), the two `_proof.spthy` files and
two `_result.spthy` files use the patterns from their corresponding unsuffixed theories.
In [5G EAP-TLS](external/5g-eap-tls/), the patterns come from the
[authors’ model](https://github.com/luojiazhishu/5G-EAP-TLS-Model/blob/38731bf6a8196a5d88db7858ace82d6df1674489/5G-EAP-TLS.spthy).
These edits affect proof search. The rules, restrictions, lemma statements and recorded proof steps are unchanged.
The historical 5G replay module uses the original upstream spacing.

## Case descriptors

A Tamarin `.spthy` file can contain several named lemmas. Flags supplied with `-D` determine which rules, restrictions and lemmas apply. We check each selected configuration separately in Lean.

Each external case study has a `case.toml` next to its models. In the Tamarin distribution, the descriptor usually sits next to the directory it describes, as in [sp14.toml](distribution/examples/sp14.toml). Resolve `path`, `file` and relative `url` values from the directory containing the descriptor.

- `[source]` records the upstream URL and licence for an external case study. Set `fetch = true` to retrieve a licensed model with [fetch_models.py](../fetch_models.py).
- `[[file]]` identifies a model by `path` and records its `sha256` for external inputs. By default, the corpus includes the configuration without flags. Set `plain = false` to omit it.
- `[[variant]]` gives the `file` and `flags` for one configuration. A variant without flags describes the default configuration. The optional `name` identifies the configuration and `doc` explains the choice of flags.
- Both files and variants can specify `lemmas` to select lemma names by pattern (all by default) and `module` to name the corresponding Lean module.
- `[[skip]]` explains why the corpus omits a file or a set of flags.
- `[file.paper]` or `[variant.paper]` identifies the publication. Each `[[file.claim]]` or `[[variant.claim]]` records the published result for one lemma (`verified`, `falsified` or `undetermined`) and its supporting evidence.

## Lean results

The `theory` column and the frozen inventories use stable identifiers. The prefix `corpus-large/` in an identifier corresponds to `corpus/external/` on disk. Use `source` for the actual file path.

The [proof index](../proofs/index.tsv) gives one result per lemma and configuration. Match the file path from the study project root (`source`), the comma-separated `flags` (blank if none) and the `lemma` name.

For example, [`HPagree.spthy`](distribution/examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree.spthy) has three lemmas and four configurations, giving 12 rows. For `agree_HE`, Lean proves the lemma (`holds`) with `-D infallible` and refutes it (`fails`) with `-D untrained`.
