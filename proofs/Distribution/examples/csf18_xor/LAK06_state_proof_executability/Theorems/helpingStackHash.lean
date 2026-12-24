import Distribution.examples.csf18_xor.LAK06_state_proof_executability.SharedResults.XorLAK06StateProofExecutabilityProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_executability.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_executability.deep _root_.LAK06_state_proof_executability.helpingStackHash.deep :=
  _root_.LAK06_state_proof_executability.helpingStackHash.holds
