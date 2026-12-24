import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.AcStateLAK06TagAgreementProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.noninjectiveagreementTAG` of `examples/csf26-ac/jcs19-xor-UD/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.noninjectiveagreementTAG.deep :=
  LAK06_state.noninjectiveagreementTAG.semantics_iff.2 LAK06_state.NamedAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.noninjectiveagreementTAG.holds via LAK06_state.NamedAgreement.noninjectiveagreementTAG_proof
