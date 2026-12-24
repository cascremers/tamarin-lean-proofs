import Distribution.examples.jcs18.Shared.Dnp3AmoahDYProofs
import Distribution.examples.jcs18.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs18.Shared.Dnp3AmoahDYProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DNP3_incorrect.sessionkeys_sourced` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy`, `examples/jcs18/dnp3-amoah-attack.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3_incorrect.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3_incorrect.deep DNP3_incorrect.sessionkeys_sourced.deep :=
  DNP3_incorrect.sessionkeys_sourced.semantics_iff.2 DNP3_incorrect.sessionkeys_sourced_proof
#semantics_holds_axioms DNP3_incorrect.sessionkeys_sourced.holds via DNP3_incorrect.sessionkeys_sourced_proof

/-- `DNP3_incorrect.update_key_sourced` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy`, `examples/jcs18/dnp3-amoah-attack.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3_incorrect.update_key_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3_incorrect.deep DNP3_incorrect.update_key_sourced.deep :=
  DNP3_incorrect.update_key_sourced.semantics_iff.2 DNP3_incorrect.update_key_sourced_proof
#semantics_holds_axioms DNP3_incorrect.update_key_sourced.holds via DNP3_incorrect.update_key_sourced_proof
