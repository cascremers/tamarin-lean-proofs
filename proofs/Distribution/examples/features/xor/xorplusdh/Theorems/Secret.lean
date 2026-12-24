import Distribution.examples.features.xor.xorplusdh.Replay.Secret
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `XorPlusDHTest.Secret` of `examples/features/xor/xorplusdh.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.xorplusdh.Secret.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.XorPlusDHTest.deep _root_.XorPlusDHTest.Secret.deep :=
  XorPlusDHTest.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.xorplusdh.Secret.fails via XorPlusDHTest.Replay.refutation
