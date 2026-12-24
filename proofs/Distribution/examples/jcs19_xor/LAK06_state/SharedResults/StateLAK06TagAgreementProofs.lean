import Distribution.examples.jcs19_xor.LAK06_state.StateLAK06TagAgreementProofs
import Distribution.examples.jcs19_xor.LAK06_state.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs19_xor.LAK06_state.StateLAK06TagAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state.noninjectiveagreementTAG` of `examples/features/xor/LAK06_state.spthy`, `examples/jcs19-xor/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state.deep LAK06_state.noninjectiveagreementTAG.deep :=
  LAK06_state.noninjectiveagreementTAG.semantics_iff.2 LAK06_state.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms LAK06_state.noninjectiveagreementTAG.holds via LAK06_state.TagAgreement.noninjectiveagreementTAG_proof
