import Distribution.examples.ake.bilinear.TAK1_eCK_like.Replay.Session_Key_Secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TAK1.Session_Key_Secrecy` of `examples/ake/bilinear/TAK1_eCK_like.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.TAK1_eCK_like.Session_Key_Secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1.deep _root_.TAK1.Session_Key_Secrecy.deep :=
  TAK1.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.TAK1_eCK_like.Session_Key_Secrecy.fails via TAK1.Replay.refutation
