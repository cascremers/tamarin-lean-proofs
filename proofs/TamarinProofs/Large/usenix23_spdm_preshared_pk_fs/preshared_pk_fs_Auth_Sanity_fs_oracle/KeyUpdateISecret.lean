import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPkFs.KeyUpdateISecret

theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_fs.preshared_pk_fs_Auth_Sanity_fs_oracle.KeyUpdateISecret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_fs.deep _root_.spdm_pk_fs.KeyUpdateISecret.deep :=
  _root_.spdm_pk_fs.KeyUpdateISecret.holds
