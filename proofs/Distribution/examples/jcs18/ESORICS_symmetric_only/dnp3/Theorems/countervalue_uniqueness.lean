import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Dnp3SymmProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.Dnp3Symm
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.countervalue_uniqueness` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.countervalue_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.countervalue_uniqueness.deep :=
  DNP3.countervalue_uniqueness.semantics_iff.2 DNP3.countervalue_uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.countervalue_uniqueness.holds via DNP3.countervalue_uniqueness_proof
