import Distribution.examples.jcs18.dnp3_proven.Theory
import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedRuleSubset
import Generated.SemanticResults.Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAlivenessProofs

namespace DNP3AsymmProven

theorem asdu_aliveness_proof : asdu_aliveness :=
  asdu_aliveness.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.asdu_aliveness.holds rfl)

end DNP3AsymmProven
