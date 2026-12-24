import Distribution.examples.jcs18.dnp3.Dnp3
import Distribution.examples.jcs18.dnp3.Dnp3SourceRuleSubset
import Generated.SemanticResults.Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAlivenessProofs

namespace DNP3Asymm

theorem asdu_aliveness_proof : asdu_aliveness := by
  apply asdu_aliveness.semantics_iff.1
  intro tr adm θ sorted
  have known := of_trace_model DNP3AsymmTraceExists.asdu_aliveness.holds rfl tr adm θ sorted
  simp only [DNP3AsymmTraceExists.asdu_aliveness.deep, asdu_aliveness.deep,
    Tamarin.Semantics.Sat, and_assoc] at known ⊢
  exact known

end DNP3Asymm
