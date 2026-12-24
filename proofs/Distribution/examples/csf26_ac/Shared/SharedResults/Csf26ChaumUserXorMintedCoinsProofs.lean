import Distribution.examples.csf26_ac.Shared.Csf26ChaumUserXorMintedCoinsProofs
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.Csf26ChaumUserXorMintedCoinsProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Chaum_Offline_Anonymity.coins` of `examples/csf26-ac/fast/chaum_offline_anonymity.spthy`, `examples/csf26-ac/jcs19-xor-UD/chaum_offline_anonymity.spthy` holds in Tamarin's trace semantics. -/
theorem Chaum_Offline_Anonymity.coins.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Chaum_Offline_Anonymity.deep Chaum_Offline_Anonymity.coins.deep :=
  Chaum_Offline_Anonymity.coins_proof
#semantics_holds_axioms Chaum_Offline_Anonymity.coins.holds via Chaum_Offline_Anonymity.coins_proof
