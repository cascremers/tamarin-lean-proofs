import Distribution.examples.jcs18.Shared.BeyondDnp3AmoahCSQProofs
import Distribution.examples.jcs18.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs18.Shared.BeyondDnp3AmoahCSQProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DNP3_incorrect.CSQ_Uniqueness` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy`, `examples/jcs18/dnp3-amoah-attack.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3_incorrect.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3_incorrect.deep DNP3_incorrect.CSQ_Uniqueness.deep :=
  DNP3_incorrect.CSQ_Uniqueness.semantics_iff.2 DNP3_incorrect.CSQ_Uniqueness_proof
#semantics_holds_axioms DNP3_incorrect.CSQ_Uniqueness.holds via DNP3_incorrect.CSQ_Uniqueness_proof
