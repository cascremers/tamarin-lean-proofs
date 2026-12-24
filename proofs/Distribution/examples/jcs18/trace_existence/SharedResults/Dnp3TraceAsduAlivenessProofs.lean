import Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAlivenessProofs
import Distribution.examples.jcs18.trace_existence.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAlivenessProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DNP3AsymmTraceExists.asdu_aliveness` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.asdu_aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.asdu_aliveness.deep :=
  DNP3AsymmTraceExists.asdu_aliveness.semantics_iff.2 DNP3AsymmTraceExists.asdu_aliveness_proof
#semantics_holds_axioms DNP3AsymmTraceExists.asdu_aliveness.holds via DNP3AsymmTraceExists.asdu_aliveness_proof
