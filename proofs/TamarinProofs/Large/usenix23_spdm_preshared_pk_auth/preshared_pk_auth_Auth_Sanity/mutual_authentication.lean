import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPkAuth.mutual_authentication

theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_auth.preshared_pk_auth_Auth_Sanity.mutual_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_auth.deep _root_.spdm_pk_auth.mutual_authentication.deep :=
  _root_.spdm_pk_auth.mutual_authentication.holds
