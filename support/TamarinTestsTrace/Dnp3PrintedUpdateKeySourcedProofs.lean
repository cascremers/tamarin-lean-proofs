import TamarinTests.BeyondDnp3Proven
import TamarinTestsTrace.Dnp3PrintedRuleSubset

namespace DNP3AsymmProven

theorem update_key_sourced_proof : update_key_sourced :=
  update_key_sourced.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.update_key_sourced.holds rfl)

end DNP3AsymmProven
