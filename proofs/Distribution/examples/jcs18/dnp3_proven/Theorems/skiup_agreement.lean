import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedSkiupAgreementProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.skiup_agreement` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.skiup_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.skiup_agreement.deep :=
  DNP3AsymmProven.skiup_agreement.semantics_iff.2 DNP3AsymmProven.skiup_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.skiup_agreement.holds via DNP3AsymmProven.skiup_agreement_proof
