import Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.PrintedTagStateLAK06TagAgreementProofs
import Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.PrintedTagStateLAK06TagAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_proof_niagreeTag.noninjectiveagreementTAG` of `examples/csf18-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy`, `examples/jcs19-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_niagreeTag.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_niagreeTag.deep LAK06_state_proof_niagreeTag.noninjectiveagreementTAG.deep :=
  LAK06_state_proof_niagreeTag.noninjectiveagreementTAG.semantics_iff.2 LAK06_state_proof_niagreeTag.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms LAK06_state_proof_niagreeTag.noninjectiveagreementTAG.holds via LAK06_state_proof_niagreeTag.TagAgreement.noninjectiveagreementTAG_proof
