import Distribution.examples.features.xor.chaum_offline_anonymity.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chaum_Offline_Anonymity.coins` of `examples/features/xor/chaum_offline_anonymity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.chaum_offline_anonymity.coins.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Offline_Anonymity.deep _root_.Chaum_Offline_Anonymity.coins.deep :=
  Chaum_Offline_Anonymity.coins_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.chaum_offline_anonymity.coins.holds via Chaum_Offline_Anonymity.coins_proof
