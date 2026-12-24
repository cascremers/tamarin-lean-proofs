import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweInitiatorInjectiveProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import TamarinDyLean.SemanticsHolds

/-- `YahalomLowe.injectiveagreement_A` of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YahalomLowe.deep _root_.YahalomLowe.injectiveagreement_A.deep :=
  YahalomLowe.injectiveagreement_A.semantics_iff.2 YahalomLowe.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.injectiveagreement_A.holds via YahalomLowe.injectiveagreement_A_proof
