import Distribution.examples.csf18_xor.LAK06_state_proof_executability.XorLAK06StateProofExecutabilityProofs
import Distribution.examples.csf18_xor.LAK06_state_proof_executability.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_proof_executability.XorLAK06StateProofExecutabilityProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_proof_executability.helpingStackHash` of `examples/csf18-xor/LAK06_state_proof-executability.spthy`, `examples/jcs19-xor/LAK06_state_proof-executability.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_executability.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_executability.deep LAK06_state_proof_executability.helpingStackHash.deep :=
  LAK06_state_proof_executability.helpingStackHash.semantics_iff.2 LAK06_state_proof_executability.helpingStackHash_proof
#semantics_holds_axioms LAK06_state_proof_executability.helpingStackHash.holds via LAK06_state_proof_executability.helpingStackHash_proof

/-- `LAK06_state_proof_executability.helpingUpdateKey` of `examples/csf18-xor/LAK06_state_proof-executability.spthy`, `examples/jcs19-xor/LAK06_state_proof-executability.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_executability.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_executability.deep LAK06_state_proof_executability.helpingUpdateKey.deep :=
  LAK06_state_proof_executability.helpingUpdateKey.semantics_iff.2 LAK06_state_proof_executability.helpingUpdateKey_proof
#semantics_holds_axioms LAK06_state_proof_executability.helpingUpdateKey.holds via LAK06_state_proof_executability.helpingUpdateKey_proof
