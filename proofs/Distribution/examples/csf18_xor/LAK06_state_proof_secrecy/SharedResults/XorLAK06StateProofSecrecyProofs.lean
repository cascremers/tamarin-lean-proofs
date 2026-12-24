import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.XorLAK06StateProofSecrecyProofs
import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.XorLAK06StateProofSecrecyProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_proof_secrecy.helpingStackHash` of `examples/csf18-xor/LAK06_state_proof-secrecy.spthy`, `examples/jcs19-xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_secrecy.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_secrecy.deep LAK06_state_proof_secrecy.helpingStackHash.deep :=
  LAK06_state_proof_secrecy.helpingStackHash.semantics_iff.2 LAK06_state_proof_secrecy.helpingStackHash_proof
#semantics_holds_axioms LAK06_state_proof_secrecy.helpingStackHash.holds via LAK06_state_proof_secrecy.helpingStackHash_proof

/-- `LAK06_state_proof_secrecy.helpingUpdateKey` of `examples/csf18-xor/LAK06_state_proof-secrecy.spthy`, `examples/jcs19-xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_secrecy.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_secrecy.deep LAK06_state_proof_secrecy.helpingUpdateKey.deep :=
  LAK06_state_proof_secrecy.helpingUpdateKey.semantics_iff.2 LAK06_state_proof_secrecy.helpingUpdateKey_proof
#semantics_holds_axioms LAK06_state_proof_secrecy.helpingUpdateKey.holds via LAK06_state_proof_secrecy.helpingUpdateKey_proof
