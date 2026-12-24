import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.executable` of `examples/csf26-ac/jcs19-xor-UD/CH07_pair.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.executable.deep :=
  CH07.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.executable.holds via CH07.Replay.proof
