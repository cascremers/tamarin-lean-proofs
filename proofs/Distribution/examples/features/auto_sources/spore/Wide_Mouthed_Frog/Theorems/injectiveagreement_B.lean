import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.Replay.injectiveagreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrog.injectiveagreement_B` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.injectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrog.deep _root_.WmFrog.injectiveagreement_B.deep :=
  WmFrog.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.injectiveagreement_B.fails via WmFrog.Replay.refutation
