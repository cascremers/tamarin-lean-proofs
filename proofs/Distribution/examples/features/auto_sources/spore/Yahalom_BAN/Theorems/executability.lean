import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom_BAN.executability` of `examples/features/auto-sources/spore/Yahalom_BAN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_BAN.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom_BAN.deep _root_.Yahalom_BAN.executability.deep :=
  Yahalom_BAN.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_BAN.executability.holds via Yahalom_BAN.Replay.proof
