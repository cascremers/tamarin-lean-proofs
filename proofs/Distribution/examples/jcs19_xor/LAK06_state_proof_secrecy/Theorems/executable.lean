import Distribution.examples.jcs19_xor.LAK06_state_proof_secrecy.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_secrecy.executable` of `examples/jcs19-xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LAK06_state_proof_secrecy.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_secrecy.deep _root_.LAK06_state_proof_secrecy.executable.deep :=
  LAK06_state_proof_secrecy.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LAK06_state_proof_secrecy.executable.holds via LAK06_state_proof_secrecy.Replay.executable_proof
