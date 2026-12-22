import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPskAuth.UniqueThreadsInit

theorem TamarinProofs.Large.usenix23_spdm_preshared_psk_auth.preshared_psk_auth_Auth_Sanity_Secrecy.UniqueThreadsInit.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_psk_auth.deep _root_.spdm_psk_auth.UniqueThreadsInit.deep :=
  _root_.spdm_psk_auth.UniqueThreadsInit.holds
