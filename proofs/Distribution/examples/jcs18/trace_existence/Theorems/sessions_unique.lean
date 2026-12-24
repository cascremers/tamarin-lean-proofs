import Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsUniqueProofs
import Distribution.examples.jcs18.trace_existence.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmTraceExists.sessions_unique` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.sessions_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.sessions_unique.deep :=
  DNP3AsymmTraceExists.sessions_unique.semantics_iff.2 DNP3AsymmTraceExists.sessions_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.trace_existence.sessions_unique.holds via DNP3AsymmTraceExists.sessions_unique_proof
