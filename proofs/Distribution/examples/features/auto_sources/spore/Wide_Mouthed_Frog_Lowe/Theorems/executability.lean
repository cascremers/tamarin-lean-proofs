import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrogLowe.executability` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrogLowe.deep _root_.WmFrogLowe.executability.deep :=
  WmFrogLowe.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.executability.holds via WmFrogLowe.Replay.proof
