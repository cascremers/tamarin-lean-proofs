import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmKeyExchangeAuthUnrestricted.SecretLtk

theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.SecretLtk.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex_unrestricted.deep _root_.spdm_kex_unrestricted.SecretLtk.deep :=
  _root_.spdm_kex_unrestricted.SecretLtk.holds
