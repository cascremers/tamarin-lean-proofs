import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweResponderAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Denning_Sacco_Lowe_SK.noninjectiveagreement_B` of `examples/features/auto-sources/spore/Denning-Sacco-SK-Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.noninjectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Denning_Sacco_Lowe_SK.deep _root_.Denning_Sacco_Lowe_SK.noninjectiveagreement_B.deep :=
  Denning_Sacco_Lowe_SK.noninjectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.noninjectiveagreement_B.holds via Denning_Sacco_Lowe_SK.noninjectiveagreement_B_proof
