import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweInitiatorAgreementProofs
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YahalomLowe.noninjectiveagreement_A` of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.noninjectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YahalomLowe.deep _root_.YahalomLowe.noninjectiveagreement_A.deep :=
  YahalomLowe.noninjectiveagreement_A.semantics_iff.2 YahalomLowe.noninjectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.noninjectiveagreement_A.holds via YahalomLowe.noninjectiveagreement_A_proof
