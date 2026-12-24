import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedUpdateKeyAgreementProofs
import Generated.Correspondence.Distribution.examples.jcs18.dnp3_proven.Theory
import TamarinDyLean.SemanticsHolds

/-- `DNP3AsymmProven.update_key_agreement` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.update_key_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.update_key_agreement.deep :=
  DNP3AsymmProven.update_key_agreement.semantics_iff.2 DNP3AsymmProven.update_key_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.update_key_agreement.holds via DNP3AsymmProven.update_key_agreement_proof
