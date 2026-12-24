import Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.Replay.Session_Key_Secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TAK1_eCK_like.Session_Key_Secrecy` of `examples/csf26-ac/multiset-UD/bilinear/TAK1_eCK_like.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.Session_Key_Secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1_eCK_like.deep _root_.TAK1_eCK_like.Session_Key_Secrecy.deep :=
  TAK1_eCK_like.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.Session_Key_Secrecy.fails via TAK1_eCK_like.Replay.refutation
