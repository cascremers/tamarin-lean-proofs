import Distribution.examples.csf18_xor.LAK06_state_proof_executability.PrintedStateLAK06TagAgreementProofs
import Distribution.examples.csf18_xor.LAK06_state_proof_executability.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_proof_executability.PrintedStateLAK06TagAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_proof_executability.noninjectiveagreementTAG` of `examples/csf18-xor/LAK06_state_proof-executability.spthy`, `examples/jcs19-xor/LAK06_state_proof-executability.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_executability.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_executability.deep LAK06_state_proof_executability.noninjectiveagreementTAG.deep :=
  LAK06_state_proof_executability.noninjectiveagreementTAG.semantics_iff.2 LAK06_state_proof_executability.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms LAK06_state_proof_executability.noninjectiveagreementTAG.holds via LAK06_state_proof_executability.TagAgreement.noninjectiveagreementTAG_proof
