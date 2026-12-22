import TamarinSemanticsHolds.CorpusLarge.Usenix23SpdmDeviceAttestation.ResponderAuth

theorem TamarinProofs.Large.usenix23_spdm_device_attestation.device_attestation_corpus_Sanity_fast.ResponderAuth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.initphase_device_attestation.deep _root_.initphase_device_attestation.ResponderAuth.deep :=
  _root_.initphase_device_attestation.ResponderAuth.holds
