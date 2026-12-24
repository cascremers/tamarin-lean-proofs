import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomResponderAgreementProofs
import Distribution.examples.features.auto_sources.spore.Yahalom.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom.noninjectiveagreement_B` of `examples/features/auto-sources/spore/Yahalom.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.noninjectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom.deep _root_.Yahalom.noninjectiveagreement_B.deep :=
  Yahalom.noninjectiveagreement_B.semantics_iff.2 Yahalom.noninjectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.noninjectiveagreement_B.holds via Yahalom.noninjectiveagreement_B_proof
