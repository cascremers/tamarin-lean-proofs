import Distribution.examples.jcs18.dnp3_proven.Theory
import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedRuleSubset

namespace DNP3AsymmProven

theorem update_key_agreement_proof : update_key_agreement :=
  update_key_agreement.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.update_key_agreement.holds rfl)

end DNP3AsymmProven
