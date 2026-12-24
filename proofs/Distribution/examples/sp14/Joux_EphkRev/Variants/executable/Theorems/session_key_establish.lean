import Distribution.examples.sp14.Joux_EphkRev.Variants.executable.Replay.session_key_establish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Joux_EphkRev_executable.session_key_establish` of `examples/sp14/Joux_EphkRev+executable.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.Joux_EphkRev_executable.session_key_establish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux_EphkRev_executable.deep _root_.Joux_EphkRev_executable.session_key_establish.deep :=
  Joux_EphkRev_executable.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.Joux_EphkRev_executable.session_key_establish.holds via Joux_EphkRev_executable.Replay.proof
