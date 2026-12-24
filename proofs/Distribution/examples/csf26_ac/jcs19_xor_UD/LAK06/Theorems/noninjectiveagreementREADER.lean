import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.Csf26LAK06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06.noninjectiveagreementREADER` of `examples/csf26-ac/jcs19-xor-UD/LAK06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.noninjectiveagreementREADER.deep :=
  LAK06.Replay.noninjectiveagreementREADER_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.noninjectiveagreementREADER.fails via LAK06.Replay.noninjectiveagreementREADER_refutation
