import Distribution.examples.ake.bilinear.RYY_PFS.Replay.key_secrecy_PFS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RYY.key_secrecy_PFS` of `examples/ake/bilinear/RYY_PFS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.RYY_PFS.key_secrecy_PFS.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RYY.deep _root_.RYY.key_secrecy_PFS.deep :=
  RYY.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.RYY_PFS.key_secrecy_PFS.fails via RYY.Replay.refutation
