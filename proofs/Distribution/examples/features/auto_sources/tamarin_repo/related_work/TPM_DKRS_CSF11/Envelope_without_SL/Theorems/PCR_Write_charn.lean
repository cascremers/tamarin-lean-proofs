import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_Envelope.PCR_Write_charn` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/Envelope-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.PCR_Write_charn.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_Envelope.deep _root_.TPM_Envelope.PCR_Write_charn.deep :=
  TPM_Envelope.PCR_Write_charn.semantics_iff.2 TPM_Envelope.PCR_Write_charn_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.PCR_Write_charn.holds via TPM_Envelope.PCR_Write_charn_proof
