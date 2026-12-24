import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedMixedAsduAgreementImpliesModeAgreementProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.asdu_agreement_implies_mode_agreement` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.asdu_agreement_implies_mode_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.asdu_agreement_implies_mode_agreement.deep :=
  DNP3AsymmProven.asdu_agreement_implies_mode_agreement.semantics_iff.2 DNP3AsymmProven.asdu_agreement_implies_mode_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.asdu_agreement_implies_mode_agreement.holds via DNP3AsymmProven.asdu_agreement_implies_mode_agreement_proof
