import Distribution.examples.features.xor.LAK06.Replay.noninjectiveagreementREADER
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06.noninjectiveagreementREADER` of `examples/features/xor/LAK06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.LAK06.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.noninjectiveagreementREADER.deep :=
  LAK06.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.LAK06.noninjectiveagreementREADER.fails via LAK06.Replay.refutation
