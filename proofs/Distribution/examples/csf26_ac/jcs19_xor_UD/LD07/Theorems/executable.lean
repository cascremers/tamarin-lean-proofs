import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.Csf26LD07ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.executable` of `examples/csf26-ac/jcs19-xor-UD/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.executable.deep :=
  LD07.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.executable.holds via LD07.Replay.executable_proof
