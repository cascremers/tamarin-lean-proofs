import Distribution.examples.jcs18.trace_existence.SharedResults.Dnp3TraceExistsDYProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.sessionkeys_sourced.deep :=
  _root_.DNP3AsymmTraceExists.sessionkeys_sourced.holds
