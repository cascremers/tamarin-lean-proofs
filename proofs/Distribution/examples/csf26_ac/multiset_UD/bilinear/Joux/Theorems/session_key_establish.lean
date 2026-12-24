import Distribution.examples.csf26_ac.multiset_UD.bilinear.Joux.Replay.session_key_establish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Joux.session_key_establish` of `examples/csf26-ac/multiset-UD/bilinear/Joux.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.Joux.session_key_establish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux.deep _root_.Joux.session_key_establish.deep :=
  Joux.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.Joux.session_key_establish.holds via Joux.Replay.proof
