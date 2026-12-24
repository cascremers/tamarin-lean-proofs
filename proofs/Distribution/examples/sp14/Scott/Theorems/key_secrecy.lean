import Distribution.examples.sp14.Scott.Replay.key_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scott.key_secrecy` of `examples/sp14/Scott.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.Scott.key_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scott.deep _root_.Scott.key_secrecy.deep :=
  Scott.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.Scott.key_secrecy.fails via Scott.Replay.refutation
