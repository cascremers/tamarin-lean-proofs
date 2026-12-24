import Distribution.examples.jcs18.trace_existence.Replay.exists_trace
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmTraceExists.exists_trace` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.exists_trace.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.exists_trace.deep :=
  DNP3AsymmTraceExists.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.trace_existence.exists_trace.holds via DNP3AsymmTraceExists.Replay.proof
