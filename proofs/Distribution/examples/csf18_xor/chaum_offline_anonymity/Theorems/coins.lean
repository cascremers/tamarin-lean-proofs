import Distribution.examples.csf18_xor.chaum_offline_anonymity.Proofs
import Distribution.examples.csf18_xor.chaum_offline_anonymity.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chaum_Offline_Anonymity.coins` of `examples/csf18-xor/chaum_offline_anonymity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.chaum_offline_anonymity.coins.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Offline_Anonymity.deep _root_.Chaum_Offline_Anonymity.coins.deep :=
  Chaum_Offline_Anonymity.coins.semantics_iff.2 Chaum_Offline_Anonymity.Coins.coins_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.chaum_offline_anonymity.coins.holds via Chaum_Offline_Anonymity.Coins.coins_proof
