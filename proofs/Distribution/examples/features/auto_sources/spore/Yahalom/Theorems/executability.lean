import Distribution.examples.features.auto_sources.spore.Yahalom.BeyondYahalomAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.Yahalom.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom.executability` of `examples/features/auto-sources/spore/Yahalom.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom.deep _root_.Yahalom.executability.deep :=
  Yahalom.executability.semantics_iff.2 Yahalom.executability_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.executability.holds via Yahalom.executability_proof
