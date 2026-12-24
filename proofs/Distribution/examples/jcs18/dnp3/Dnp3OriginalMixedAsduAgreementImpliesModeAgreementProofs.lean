import Distribution.examples.jcs18.dnp3.Dnp3
import Distribution.examples.jcs18.dnp3.Dnp3SourceRuleSubset
import Generated.SemanticResults.Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAgreementImpliesModeAgreementProofs

namespace DNP3Asymm

theorem asdu_agreement_implies_mode_agreement_proof : asdu_agreement_implies_mode_agreement := by
  apply asdu_agreement_implies_mode_agreement.semantics_iff.1
  intro tr adm θ sorted
  have known := of_trace_model DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement.holds rfl tr adm θ sorted
  simp only [DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement.deep, asdu_agreement_implies_mode_agreement.deep,
    Tamarin.Semantics.Sat, and_assoc] at known ⊢
  exact known

end DNP3Asymm
