import Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.Replay.session_key_establish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TAK1_eCK_like.session_key_establish` of `examples/csf26-ac/multiset-UD/bilinear/TAK1_eCK_like.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.session_key_establish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1_eCK_like.deep _root_.TAK1_eCK_like.session_key_establish.deep :=
  TAK1_eCK_like.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.session_key_establish.holds via TAK1_eCK_like.Replay.proof
