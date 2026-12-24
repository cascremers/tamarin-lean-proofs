import Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsUniqueProofs
import Distribution.examples.jcs18.trace_existence.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmTraceExists.asdu_injective_agreement` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.trace_existence.asdu_injective_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmTraceExists.deep _root_.DNP3AsymmTraceExists.asdu_injective_agreement.deep :=
  DNP3AsymmTraceExists.asdu_injective_agreement.semantics_iff.2 DNP3AsymmTraceExists.asdu_injective_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.trace_existence.asdu_injective_agreement.holds via DNP3AsymmTraceExists.asdu_injective_agreement_proof
