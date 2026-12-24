import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomInitiatorAgreementProofs
import Distribution.examples.features.auto_sources.spore.Yahalom.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom.noninjectiveagreement_A` of `examples/features/auto-sources/spore/Yahalom.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.noninjectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom.deep _root_.Yahalom.noninjectiveagreement_A.deep :=
  Yahalom.noninjectiveagreement_A.semantics_iff.2 Yahalom.noninjectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom.noninjectiveagreement_A.holds via Yahalom.noninjectiveagreement_A_proof
