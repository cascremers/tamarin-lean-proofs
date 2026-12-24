import Distribution.examples.ake.bilinear.Joux.Replay.session_key_establish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Joux.session_key_establish` of `examples/ake/bilinear/Joux.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Joux.session_key_establish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux.deep _root_.Joux.session_key_establish.deep :=
  Joux.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Joux.session_key_establish.holds via Joux.Replay.proof
