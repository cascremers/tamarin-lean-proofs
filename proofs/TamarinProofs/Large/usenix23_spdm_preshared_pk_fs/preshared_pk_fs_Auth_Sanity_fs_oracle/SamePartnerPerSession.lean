import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPkFs.SamePartnerPerSession

theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_fs.preshared_pk_fs_Auth_Sanity_fs_oracle.SamePartnerPerSession.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_fs.deep _root_.spdm_pk_fs.SamePartnerPerSession.deep :=
  _root_.spdm_pk_fs.SamePartnerPerSession.holds
