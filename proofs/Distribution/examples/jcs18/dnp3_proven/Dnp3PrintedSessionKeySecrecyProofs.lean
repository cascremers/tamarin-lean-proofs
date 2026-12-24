import Distribution.examples.jcs18.dnp3_proven.Theory
import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedRuleSubset

namespace DNP3AsymmProven

theorem session_key_secrecy_proof : session_key_secrecy :=
  session_key_secrecy.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.session_key_secrecy.holds rfl)

end DNP3AsymmProven
