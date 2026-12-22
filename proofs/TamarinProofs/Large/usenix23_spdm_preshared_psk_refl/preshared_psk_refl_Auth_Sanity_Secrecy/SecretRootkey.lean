import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPskRefl.SecretRootkey

theorem TamarinProofs.Large.usenix23_spdm_preshared_psk_refl.preshared_psk_refl_Auth_Sanity_Secrecy.SecretRootkey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_psk_refl.deep _root_.spdm_psk_refl.SecretRootkey.deep :=
  _root_.spdm_psk_refl.SecretRootkey.holds
