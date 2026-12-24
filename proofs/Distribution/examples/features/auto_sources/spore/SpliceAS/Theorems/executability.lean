import Distribution.examples.features.auto_sources.spore.SpliceAS.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS.executability` of `examples/features/auto-sources/spore/SpliceAS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS.deep _root_.SpliceAS.executability.deep :=
  SpliceAS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.executability.holds via SpliceAS.Replay.proof
