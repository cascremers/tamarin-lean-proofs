import Distribution.examples.jcs18.trace_existence.BeyondDnp3TraceExistsCSQProofs
import Generated.Correspondence.Distribution.examples.jcs18.trace_existence.Theory
import TamarinDyLean.SemanticsHolds

/-- `DNP3AsymmTraceExists.CSQ_Uniqueness` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.CSQ_Uniqueness.deep :=
  DNP3AsymmTraceExists.CSQ_Uniqueness.semantics_iff.2 DNP3AsymmTraceExists.CSQ_Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.trace_existence.CSQ_Uniqueness.holds via DNP3AsymmTraceExists.CSQ_Uniqueness_proof
