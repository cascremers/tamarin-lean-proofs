import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmKeyExchangeAuth.mutual_authentication_TLS

theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.mutual_authentication_TLS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex.deep _root_.spdm_kex.mutual_authentication_TLS.deep :=
  _root_.spdm_kex.mutual_authentication_TLS.holds
