import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Csf26OTYT06ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.executable` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.executable.deep :=
  OTYT06.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.executable.holds via OTYT06.Replay.executable_proof
