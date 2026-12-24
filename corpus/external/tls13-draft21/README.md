# TLS 1.3 draft 21

Run `python3 fetch_models.py tls13-draft21` from the [study project root](../../../README.md#fetch-external-models) before building.

These are the 16 saved Tamarin theories from [TLS13Tamarin, revision 6726237](https://github.com/tls13tamarin/TLS13Tamarin/tree/67262370672b2cbcc461179e9d3e87eddcfcb999/src/rev21).
All files retain their original bytes, including `proofs/lemmas.2.spthy`, extracted from
the upstream `lemmas.2.tar.gz`. Several files contain different proofs of overlapping lemmas.

The [signed inventory](../../../results/statements.tsv) records 443 all-traces statements across these files. Lean proved 438 and refuted five, all checked by the kernel. Look up both the source path and the lemma name in the [proof index](../../../proofs/index.tsv) to find the corresponding theorem.

The models use the legacy lemma attribute `[typing]`. Tamarin prints it as `[sources]`,
so the checker uses that spelling when comparing the Lean and Tamarin output.
