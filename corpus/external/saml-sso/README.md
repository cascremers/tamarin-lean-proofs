# SAML 2.0 single sign-on

This case study uses [Hartl and Đerek’s model](https://github.com/zvonac/SAML-SSO-tamarin/blob/3f9dd7cb6fd84f6eab69dcd668ed38b6ef14368b/SP_initiated_POST-Artifact/SAML_signed_norelaystate_weakid.spthy) of service-provider-initiated single sign-on with the POST and Artifact bindings. The authors selected 47 queries in four runs of the signed, no-relay-state, weak-ID model. Each result depends on the restrictions of the run that selected the query.

## SAML run settings

Each run name links to the authors’ script. Pass each flag with `-D` and each lemma selector with `--prove`. The [case descriptor](case.toml) assigns each query to exactly one Lean configuration.

| Published run | Flags | Lemma selectors | Queries | Lean configuration |
|---|---|---|---:|---|
| [Helpers](https://github.com/zvonac/SAML-SSO-tamarin/blob/3f9dd7cb6fd84f6eab69dcd668ed38b6ef14368b/SP_initiated_POST-Artifact/scripts/prove_helpers.sh) | `INCLUDE_HELPERS` | `helper*`, `https_typing*` | 9 | `ClientSP` |
| [Client–SP](https://github.com/zvonac/SAML-SSO-tamarin/blob/3f9dd7cb6fd84f6eab69dcd668ed38b6ef14368b/SP_initiated_POST-Artifact/scripts/prove_client_sp_properties.sh) | `INCLUDE_HELPERS` | `sec_Client*`, `sec_SP_Client*` | 15 | `ClientSP` |
| [Executability](https://github.com/zvonac/SAML-SSO-tamarin/blob/3f9dd7cb6fd84f6eab69dcd668ed38b6ef14368b/SP_initiated_POST-Artifact/scripts/prove_executables.sh) | `INCLUDE_EXECUTABLE`, `INCLUDE_HELPERS`, `ONE_AGENT_PER_TYPE`, `ONE_SESSION_PER_AGENT` | `executable*` | 10 | `Executables` |
| [SP–IdP](https://github.com/zvonac/SAML-SSO-tamarin/blob/3f9dd7cb6fd84f6eab69dcd668ed38b6ef14368b/SP_initiated_POST-Artifact/scripts/prove_sp_idp_properties.sh) | `INCLUDE_HELPERS`, `NO_CLIENTS` | `sec_IdP_SP*`, `sec_SP_IdP*` | 13 | `SPIdP` |

All four runs impose `Agent_Initializes_Once` and `No_Corrupt_to_Corrupt_TLS`. Helpers and Client–SP share the same flags and therefore use one Lean theory. Executability additionally allows at most one agent per role and one session per agent. SP–IdP excludes honest client sessions.

## Reconstructing the Lean input

Run `python3 fetch_models.py saml-sso` from the [proof collection root](../../../README.md#fetch-external-models). The script retrieves the original theory and reconstructs `SAML_signed_norelaystate_weakid_corpus.spthy` from the authors’ analyzed Executability and SP–IdP theories. It removes proof scripts and restores the conditional declarations while preserving the printed signatures and formulas used by the Lean proofs. The reference to `../sources.tsv` in the reconstructed file’s header predates [case.toml](case.toml), which now records the run settings.

For each of the three flag combinations, the original and reconstructed files produce identical multiset rewriting output with `tamarin-prover --output-module=msr --derivcheck-timeout=0`. The comparison covers the rules, restrictions and lemma formulas.

## Coverage

The [proof index](../../../proofs/index.tsv) records **43 current results** (40 proved and three refuted) and one historical proof of `https_typing`, a `[sources]` lemma. The remaining three queries use Tamarin’s internal `KU` facts, so the Lean reader generates no trace proposition for them.

- `helper_tls_Session_Id_Secrecy`
- `helper_Long_Term_Key_Secrecy`
- `helper_Client_Secret_Secrecy`
