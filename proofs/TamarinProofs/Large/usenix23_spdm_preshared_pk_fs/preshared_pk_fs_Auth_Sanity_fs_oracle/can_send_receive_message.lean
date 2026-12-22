import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmPresharedPkFs.can_send_receive_message

theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_fs.preshared_pk_fs_Auth_Sanity_fs_oracle.can_send_receive_message.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_fs.deep _root_.spdm_pk_fs.can_send_receive_message.deep :=
  _root_.spdm_pk_fs.can_send_receive_message.holds
