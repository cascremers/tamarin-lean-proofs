import Distribution.examples.jcs18.dnp3_proven.BeyondDnp3ProvenProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.countervalue_uniqueness` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.countervalue_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.countervalue_uniqueness.deep :=
  DNP3AsymmProven.countervalue_uniqueness.semantics_iff.2 DNP3AsymmProven.countervalue_uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.countervalue_uniqueness.holds via DNP3AsymmProven.countervalue_uniqueness_proof
