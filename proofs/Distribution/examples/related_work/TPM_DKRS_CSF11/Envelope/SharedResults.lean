import Distribution.examples.related_work.TPM_DKRS_CSF11.Envelope.Proofs
import Distribution.examples.related_work.TPM_DKRS_CSF11.Envelope.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.related_work.TPM_DKRS_CSF11.Envelope.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `TPM_Envelope.PCR_Write_charn` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/Envelope.spthy`, `examples/related_work/TPM_DKRS_CSF11/Envelope.spthy` holds in Tamarin's trace semantics. -/
theorem TPM_Envelope.PCR_Write_charn.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV TPM_Envelope.deep TPM_Envelope.PCR_Write_charn.deep :=
  TPM_Envelope.PCR_Write_charn.semantics_iff.2 TPM_Envelope.PCR_Write_charn_proof
#semantics_holds_axioms TPM_Envelope.PCR_Write_charn.holds via TPM_Envelope.PCR_Write_charn_proof

/-- `TPM_Envelope.Secret_and_Denied_exclusive` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/Envelope.spthy`, `examples/related_work/TPM_DKRS_CSF11/Envelope.spthy` holds in Tamarin's trace semantics. -/
theorem TPM_Envelope.Secret_and_Denied_exclusive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV TPM_Envelope.deep TPM_Envelope.Secret_and_Denied_exclusive.deep :=
  TPM_Envelope.Secret_and_Denied_exclusive.semantics_iff.2 TPM_Envelope.Secret_and_Denied_exclusive_proof
#semantics_holds_axioms TPM_Envelope.Secret_and_Denied_exclusive.holds via TPM_Envelope.Secret_and_Denied_exclusive_proof
