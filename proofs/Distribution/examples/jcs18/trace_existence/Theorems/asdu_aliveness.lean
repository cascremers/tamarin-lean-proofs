import Distribution.examples.jcs18.trace_existence.SharedResults.Dnp3TraceAsduAlivenessProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.asdu_aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.asdu_aliveness.deep :=
  _root_.DNP3AsymmTraceExists.asdu_aliveness.holds
