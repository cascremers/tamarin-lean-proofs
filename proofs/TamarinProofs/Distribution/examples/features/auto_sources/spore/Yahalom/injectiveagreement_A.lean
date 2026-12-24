import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomInitiatorInjectiveProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.spore.Yahalom.Theory
import TamarinDyLean.SemanticsHolds

/-- `Yahalom.injectiveagreement_A` of `examples/features/auto-sources/spore/Yahalom.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom.deep _root_.Yahalom.injectiveagreement_A.deep :=
  Yahalom.injectiveagreement_A.semantics_iff.2 Yahalom.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.injectiveagreement_A.holds via Yahalom.injectiveagreement_A_proof
