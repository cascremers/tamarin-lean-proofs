import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmKeyExchangeAuthUnrestricted.SecretRootkey

theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.SecretRootkey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex_unrestricted.deep _root_.spdm_kex_unrestricted.SecretRootkey.deep :=
  _root_.spdm_kex_unrestricted.SecretRootkey.holds
