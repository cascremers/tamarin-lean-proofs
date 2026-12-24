import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweSessionKeyProofs
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YahalomLowe.secrecy` of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YahalomLowe.deep _root_.YahalomLowe.secrecy.deep :=
  YahalomLowe.secrecy.semantics_iff.2 YahalomLowe.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.secrecy.holds via YahalomLowe.secrecy_proof
