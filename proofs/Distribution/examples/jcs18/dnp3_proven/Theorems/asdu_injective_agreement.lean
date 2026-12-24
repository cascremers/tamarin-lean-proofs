import Distribution.examples.jcs18.dnp3_proven.BeyondDnp3ProvenUniqueProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.asdu_injective_agreement` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.asdu_injective_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.asdu_injective_agreement.deep :=
  DNP3AsymmProven.asdu_injective_agreement.semantics_iff.2 DNP3AsymmProven.asdu_injective_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.asdu_injective_agreement.holds via DNP3AsymmProven.asdu_injective_agreement_proof
