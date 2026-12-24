import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomSessionKeyProofs
import Distribution.examples.features.auto_sources.spore.Yahalom.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom.secrecy` of `examples/features/auto-sources/spore/Yahalom.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom.deep _root_.Yahalom.secrecy.deep :=
  Yahalom.secrecy.semantics_iff.2 Yahalom.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.secrecy.holds via Yahalom.secrecy_proof
