import Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAgreementImpliesModeAgreementProofs
import Distribution.examples.jcs18.trace_existence.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs18.trace_existence.Dnp3TraceAsduAgreementImpliesModeAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement.deep :=
  DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement.semantics_iff.2 DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement_proof
#semantics_holds_axioms DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement.holds via DNP3AsymmTraceExists.asdu_agreement_implies_mode_agreement_proof
