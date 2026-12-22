import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPkAuth.can_endsession

theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_auth.preshared_pk_auth_Auth_Sanity.can_endsession.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_auth.deep _root_.spdm_pk_auth.can_endsession.deep :=
  _root_.spdm_pk_auth.can_endsession.holds
