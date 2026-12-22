import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmKeyExchangeAuthUnrestricted.RCertOrigin

theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.RCertOrigin.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex_unrestricted.deep _root_.spdm_kex_unrestricted.RCertOrigin.deep :=
  _root_.spdm_kex_unrestricted.RCertOrigin.holds
