import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmDeviceAttestation.UniqueRootkey

theorem TamarinProofs.Large.usenix23_spdm_device_attestation.device_attestation_corpus_Sanity_fast.UniqueRootkey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.initphase_device_attestation.deep _root_.initphase_device_attestation.UniqueRootkey.deep :=
  _root_.initphase_device_attestation.UniqueRootkey.holds
