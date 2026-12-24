import Distribution.examples.features.xor.LAK06_state_proof_executability.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.executable` of `examples/features/xor/LAK06_state_proof-executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.LAK06_state_proof_executability.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.executable.deep :=
  LAK06_state.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.LAK06_state_proof_executability.executable.holds via LAK06_state.Replay.executable_proof
