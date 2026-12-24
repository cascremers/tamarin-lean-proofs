import Distribution.examples.features.auto_sources.spore.Otway_Rees.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.executability` of `examples/features/auto-sources/spore/Otway-Rees.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.executability.deep :=
  Otway_Rees.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.executability.holds via Otway_Rees.Replay.proof
