import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_Exclusive_Secrets.exclusive_secrets` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.exclusive_secrets.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_Exclusive_Secrets.deep _root_.TPM_Exclusive_Secrets.exclusive_secrets.deep :=
  TPM_Exclusive_Secrets.exclusive_secrets.semantics_iff.2 TPM_Exclusive_Secrets.exclusive_secrets_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.exclusive_secrets.holds via TPM_Exclusive_Secrets.exclusive_secrets_proof
