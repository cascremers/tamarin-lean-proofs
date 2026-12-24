import Distribution.examples.csf18_xor.LAK06_state_proof_executability.Csf18XorLak06StateExecutionExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_executability.executable` of `examples/csf18-xor/LAK06_state_proof-executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_executability.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_executability.deep _root_.LAK06_state_proof_executability.executable.deep :=
  LAK06_state_proof_executability.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_executability.executable.holds via LAK06_state_proof_executability.Replay.executable_proof
