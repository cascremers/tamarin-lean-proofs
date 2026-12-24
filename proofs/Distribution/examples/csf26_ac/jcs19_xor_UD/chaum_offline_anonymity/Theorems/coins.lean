import Distribution.examples.csf26_ac.Shared.SharedResults.Csf26ChaumUserXorMintedCoinsProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.chaum_offline_anonymity.coins.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Offline_Anonymity.deep _root_.Chaum_Offline_Anonymity.coins.deep :=
  _root_.Chaum_Offline_Anonymity.coins.holds
