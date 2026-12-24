import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomResponderInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Yahalom.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom.injectiveagreement_B` of `examples/features/auto-sources/spore/Yahalom.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom.deep _root_.Yahalom.injectiveagreement_B.deep :=
  Yahalom.injectiveagreement_B.semantics_iff.2 Yahalom.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.injectiveagreement_B.holds via Yahalom.injectiveagreement_B_proof
