import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.BeyondYahalomLoweAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YahalomLowe.executability` of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YahalomLowe.deep _root_.YahalomLowe.executability.deep :=
  YahalomLowe.executability.semantics_iff.2 YahalomLowe.executability_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.executability.holds via YahalomLowe.executability_proof
