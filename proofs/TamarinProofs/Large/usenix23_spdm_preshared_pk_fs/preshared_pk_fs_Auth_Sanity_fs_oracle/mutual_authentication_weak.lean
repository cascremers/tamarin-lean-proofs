import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPkFs.mutual_authentication_weak

theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_fs.preshared_pk_fs_Auth_Sanity_fs_oracle.mutual_authentication_weak.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_fs.deep _root_.spdm_pk_fs.mutual_authentication_weak.deep :=
  _root_.spdm_pk_fs.mutual_authentication_weak.holds
