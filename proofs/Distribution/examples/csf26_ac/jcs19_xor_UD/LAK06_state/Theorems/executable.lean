import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.Csf26LAK06stateExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.executable` of `examples/csf26-ac/jcs19-xor-UD/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.executable.deep :=
  LAK06_state.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.executable.holds via LAK06_state.Replay.executable_proof
