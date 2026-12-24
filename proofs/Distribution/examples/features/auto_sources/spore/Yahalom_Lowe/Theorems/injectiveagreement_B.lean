import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweResponderInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YahalomLowe.injectiveagreement_B` of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YahalomLowe.deep _root_.YahalomLowe.injectiveagreement_B.deep :=
  YahalomLowe.injectiveagreement_B.semantics_iff.2 YahalomLowe.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.injectiveagreement_B.holds via YahalomLowe.injectiveagreement_B_proof
