import Generated.SemanticResults.External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.mutual_authentication

theorem TamarinProofs.Large.usenix23_spdm_preshared_psk_refl.preshared_psk_refl_Auth_Sanity_Secrecy.mutual_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_psk_refl.deep _root_.spdm_psk_refl.mutual_authentication.deep :=
  _root_.spdm_psk_refl.mutual_authentication.fails
