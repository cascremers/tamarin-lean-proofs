import Distribution.examples.jcs19_xor.LAK06_state.XorLAK06StateProofs
import Distribution.examples.jcs19_xor.LAK06_state.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs19_xor.LAK06_state.XorLAK06StateProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state.helpingStackHash` of `examples/features/xor/LAK06_state.spthy`, `examples/jcs19-xor/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state.deep LAK06_state.helpingStackHash.deep :=
  LAK06_state.helpingStackHash.semantics_iff.2 LAK06_state.helpingStackHash_proof
#semantics_holds_axioms LAK06_state.helpingStackHash.holds via LAK06_state.helpingStackHash_proof

/-- `LAK06_state.helpingUpdateKey` of `examples/features/xor/LAK06_state.spthy`, `examples/jcs19-xor/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state.deep LAK06_state.helpingUpdateKey.deep :=
  LAK06_state.helpingUpdateKey.semantics_iff.2 LAK06_state.helpingUpdateKey_proof
#semantics_holds_axioms LAK06_state.helpingUpdateKey.holds via LAK06_state.helpingUpdateKey_proof
