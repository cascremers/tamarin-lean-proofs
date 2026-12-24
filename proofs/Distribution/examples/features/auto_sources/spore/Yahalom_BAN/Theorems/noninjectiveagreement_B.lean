import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.Replay.noninjectiveagreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom_BAN.noninjectiveagreement_B` of `examples/features/auto-sources/spore/Yahalom_BAN.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_BAN.noninjectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom_BAN.deep _root_.Yahalom_BAN.noninjectiveagreement_B.deep :=
  Yahalom_BAN.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_BAN.noninjectiveagreement_B.fails via Yahalom_BAN.Replay.refutation
