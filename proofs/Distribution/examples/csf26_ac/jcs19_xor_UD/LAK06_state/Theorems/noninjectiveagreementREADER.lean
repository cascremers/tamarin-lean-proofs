import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.Csf26LAK06stateAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.noninjectiveagreementREADER` of `examples/csf26-ac/jcs19-xor-UD/LAK06_state.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.noninjectiveagreementREADER.deep :=
  LAK06_state.Attack.noninjectiveagreementREADER_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.noninjectiveagreementREADER.fails via LAK06_state.Attack.noninjectiveagreementREADER_refutation
