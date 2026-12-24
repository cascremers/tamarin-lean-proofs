import Distribution.examples.jcs18.dnp3_proven.BeyondDnp3ProvenUniqueProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.CSQ_Uniqueness` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.CSQ_Uniqueness.deep :=
  DNP3AsymmProven.CSQ_Uniqueness.semantics_iff.2 DNP3AsymmProven.CSQ_Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.CSQ_Uniqueness.holds via DNP3AsymmProven.CSQ_Uniqueness_proof
