import Distribution.examples.jcs19_xor.LAK06_state.Jcs19XorLak06StateExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.executable` of `examples/jcs19-xor/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LAK06_state.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.executable.deep :=
  LAK06_state.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LAK06_state.executable.holds via LAK06_state.Replay.executable_proof
