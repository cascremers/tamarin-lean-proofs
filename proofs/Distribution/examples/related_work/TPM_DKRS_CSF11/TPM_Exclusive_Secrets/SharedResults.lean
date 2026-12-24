import Distribution.examples.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets.Proofs
import Distribution.examples.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `TPM_Exclusive_Secrets.Unbind_PCR_charn` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy`, `examples/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TPM_Exclusive_Secrets.Unbind_PCR_charn.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV TPM_Exclusive_Secrets.deep TPM_Exclusive_Secrets.Unbind_PCR_charn.deep :=
  TPM_Exclusive_Secrets.Unbind_PCR_charn.semantics_iff.2 TPM_Exclusive_Secrets.Unbind_PCR_charn_proof
#semantics_holds_axioms TPM_Exclusive_Secrets.Unbind_PCR_charn.holds via TPM_Exclusive_Secrets.Unbind_PCR_charn_proof

/-- `TPM_Exclusive_Secrets.exclusive_secrets` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy`, `examples/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TPM_Exclusive_Secrets.exclusive_secrets.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV TPM_Exclusive_Secrets.deep TPM_Exclusive_Secrets.exclusive_secrets.deep :=
  TPM_Exclusive_Secrets.exclusive_secrets.semantics_iff.2 TPM_Exclusive_Secrets.exclusive_secrets_proof
#semantics_holds_axioms TPM_Exclusive_Secrets.exclusive_secrets.holds via TPM_Exclusive_Secrets.exclusive_secrets_proof
