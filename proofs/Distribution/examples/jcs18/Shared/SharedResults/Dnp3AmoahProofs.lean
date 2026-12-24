import Distribution.examples.jcs18.Shared.Dnp3AmoahProofs
import Distribution.examples.jcs18.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs18.Shared.Dnp3AmoahProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DNP3_incorrect.countervalue_uniqueness` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy`, `examples/jcs18/dnp3-amoah-attack.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3_incorrect.countervalue_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3_incorrect.deep DNP3_incorrect.countervalue_uniqueness.deep :=
  DNP3_incorrect.countervalue_uniqueness.semantics_iff.2 DNP3_incorrect.countervalue_uniqueness_proof
#semantics_holds_axioms DNP3_incorrect.countervalue_uniqueness.holds via DNP3_incorrect.countervalue_uniqueness_proof
