import Distribution.examples.csf18_xor.LAK06_state.Csf18StateLAK06TagAgreementProofs
import Generated.Correspondence.Distribution.examples.csf18_xor.LAK06_state.XorLAK06StateCsf18
import TamarinDyLean.SemanticsHolds

/-- `LAK06_state.noninjectiveagreementTAG` of `examples/csf18-xor/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.noninjectiveagreementTAG.deep :=
  LAK06_state.noninjectiveagreementTAG.semantics_iff.2 LAK06_state.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state.noninjectiveagreementTAG.holds via LAK06_state.TagAgreement.noninjectiveagreementTAG_proof
