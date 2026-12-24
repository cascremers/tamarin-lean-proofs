import Distribution.examples.ake.bilinear.Scott_EphkRev.Replay.key_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scott.key_secrecy` of `examples/ake/bilinear/Scott_EphkRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Scott_EphkRev.key_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scott.deep _root_.Scott.key_secrecy.deep :=
  Scott.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Scott_EphkRev.key_secrecy.fails via Scott.Replay.refutation
