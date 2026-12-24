import Distribution.examples.sp14.TAK1.Variants.executable.Replay.session_key_establish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TAK1_executable.session_key_establish` of `examples/sp14/TAK1+executable.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.TAK1_executable.session_key_establish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1_executable.deep _root_.TAK1_executable.session_key_establish.deep :=
  TAK1_executable.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.TAK1_executable.session_key_establish.holds via TAK1_executable.Replay.proof
