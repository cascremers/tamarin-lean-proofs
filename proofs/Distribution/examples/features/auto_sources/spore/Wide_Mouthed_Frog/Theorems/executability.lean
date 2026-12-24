import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrog.executability` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrog.deep _root_.WmFrog.executability.deep :=
  WmFrog.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.executability.holds via WmFrog.Replay.proof
