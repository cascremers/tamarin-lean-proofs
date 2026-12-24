import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.Replay.injectiveagreement_S
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrog.injectiveagreement_S` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.injectiveagreement_S.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrog.deep _root_.WmFrog.injectiveagreement_S.deep :=
  WmFrog.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.injectiveagreement_S.fails via WmFrog.Replay.refutation
