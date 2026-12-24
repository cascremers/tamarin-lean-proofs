import Distribution.examples.jcs18.dnp3_proven.Theory
import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedRuleSubset

namespace DNP3AsymmProven

theorem sessionkeys_sourced_proof : sessionkeys_sourced :=
  sessionkeys_sourced.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.sessionkeys_sourced.holds rfl)

end DNP3AsymmProven
