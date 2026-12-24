import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweResponderAgreementProofs
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YahalomLowe.noninjectiveagreement_B` of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.noninjectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YahalomLowe.deep _root_.YahalomLowe.noninjectiveagreement_B.deep :=
  YahalomLowe.noninjectiveagreement_B.semantics_iff.2 YahalomLowe.noninjectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.noninjectiveagreement_B.holds via YahalomLowe.noninjectiveagreement_B_proof
