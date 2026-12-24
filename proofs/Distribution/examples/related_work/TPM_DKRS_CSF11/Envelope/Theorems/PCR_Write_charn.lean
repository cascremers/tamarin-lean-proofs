import Distribution.examples.related_work.TPM_DKRS_CSF11.Envelope.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.related_work.TPM_DKRS_CSF11.Envelope.PCR_Write_charn.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_Envelope.deep _root_.TPM_Envelope.PCR_Write_charn.deep :=
  _root_.TPM_Envelope.PCR_Write_charn.holds
