import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.SharedResults.XorLAK06StateProofSecrecyProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_secrecy.deep _root_.LAK06_state_proof_secrecy.helpingStackHash.deep :=
  _root_.LAK06_state_proof_secrecy.helpingStackHash.holds
