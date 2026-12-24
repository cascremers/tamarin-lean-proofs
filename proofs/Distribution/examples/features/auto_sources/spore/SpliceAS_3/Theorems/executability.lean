import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_3.executability` of `examples/features/auto-sources/spore/SpliceAS_3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_3.deep _root_.SpliceAS_3.executability.deep :=
  SpliceAS_3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.executability.holds via SpliceAS_3.Replay.proof
