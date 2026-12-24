import Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsProofs
import Distribution.examples.jcs18.trace_existence.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmTraceExists.countervalue_uniqueness` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.countervalue_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.countervalue_uniqueness.deep :=
  DNP3AsymmTraceExists.countervalue_uniqueness.semantics_iff.2 DNP3AsymmTraceExists.countervalue_uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.trace_existence.countervalue_uniqueness.holds via DNP3AsymmTraceExists.countervalue_uniqueness_proof
