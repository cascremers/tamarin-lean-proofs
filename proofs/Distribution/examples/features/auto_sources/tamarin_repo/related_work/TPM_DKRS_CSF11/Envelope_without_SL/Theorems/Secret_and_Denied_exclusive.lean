import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_Envelope.Secret_and_Denied_exclusive` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/Envelope-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Secret_and_Denied_exclusive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_Envelope.deep _root_.TPM_Envelope.Secret_and_Denied_exclusive.deep :=
  TPM_Envelope.Secret_and_Denied_exclusive.semantics_iff.2 TPM_Envelope.Secret_and_Denied_exclusive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Secret_and_Denied_exclusive.holds via TPM_Envelope.Secret_and_Denied_exclusive_proof
