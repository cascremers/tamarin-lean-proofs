import Distribution.examples.jcs18.dnp3.Dnp3Proofs
import Distribution.examples.jcs18.dnp3.Correspondence.Dnp3
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3Asymm.countervalue_uniqueness` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.countervalue_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.countervalue_uniqueness.deep :=
  DNP3Asymm.countervalue_uniqueness.semantics_iff.2 DNP3Asymm.countervalue_uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.countervalue_uniqueness.holds via DNP3Asymm.countervalue_uniqueness_proof
