import Distribution.examples.features.auto_sources.spore.SpliceAS_2.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_2.executability` of `examples/features/auto-sources/spore/SpliceAS_2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_2.deep _root_.SpliceAS_2.executability.deep :=
  SpliceAS_2.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.executability.holds via SpliceAS_2.Replay.proof
