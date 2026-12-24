import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.Csf18XorLak06StateSecrecyExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_secrecy.executable` of `examples/csf18-xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_secrecy.deep _root_.LAK06_state_proof_secrecy.executable.deep :=
  LAK06_state_proof_secrecy.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.executable.holds via LAK06_state_proof_secrecy.Replay.executable_proof
