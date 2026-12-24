import Distribution.examples.features.xor.xor.Replay.Secret
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `XorTest.Secret` of `examples/features/xor/xor.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.xor.Secret.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.XorTest.deep _root_.XorTest.Secret.deep :=
  XorTest.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.xor.Secret.fails via XorTest.Replay.refutation
