import Distribution.examples.ake.bilinear.Chen_Kudla_eCK.Replay.key_secrecy_eCK_like
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chen_Kudla.key_secrecy_eCK_like` of `examples/ake/bilinear/Chen_Kudla_eCK.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Chen_Kudla_eCK.key_secrecy_eCK_like.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chen_Kudla.deep _root_.Chen_Kudla.key_secrecy_eCK_like.deep :=
  Chen_Kudla.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Chen_Kudla_eCK.key_secrecy_eCK_like.fails via Chen_Kudla.Replay.refutation
