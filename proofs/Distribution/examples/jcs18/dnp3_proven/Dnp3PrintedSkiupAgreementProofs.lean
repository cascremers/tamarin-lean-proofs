import Distribution.examples.jcs18.dnp3_proven.Theory
import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedRuleSubset

namespace DNP3AsymmProven

theorem skiup_agreement_proof : skiup_agreement :=
  skiup_agreement.semantics_iff.1 (of_trace_model DNP3AsymmTraceExists.skiup_agreement.holds rfl)

end DNP3AsymmProven
