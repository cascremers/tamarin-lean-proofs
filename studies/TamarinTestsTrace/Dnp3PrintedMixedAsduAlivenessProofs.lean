import TamarinTests.BeyondDnp3Proven
import TamarinTestsTrace.Dnp3PrintedRuleSubset
import TamarinSemanticsHolds.TamarinTestsTrace.Dnp3TraceAsduAlivenessProofs

namespace DNP3AsymmProven

theorem asdu_aliveness_proof : asdu_aliveness :=
  asdu_aliveness.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.asdu_aliveness.holds rfl)

end DNP3AsymmProven
