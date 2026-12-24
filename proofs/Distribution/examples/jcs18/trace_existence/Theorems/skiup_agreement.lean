import Distribution.examples.jcs18.trace_existence.SharedResults.Dnp3TraceExistsDYProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.skiup_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.skiup_agreement.deep :=
  _root_.DNP3AsymmTraceExists.skiup_agreement.holds
