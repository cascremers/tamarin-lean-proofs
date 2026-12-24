import Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1.Replay.session_key_establish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TAK1.session_key_establish` of `examples/csf26-ac/multiset-UD/bilinear/TAK1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1.session_key_establish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1.deep _root_.TAK1.session_key_establish.deep :=
  TAK1.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1.session_key_establish.holds via TAK1.Replay.proof
