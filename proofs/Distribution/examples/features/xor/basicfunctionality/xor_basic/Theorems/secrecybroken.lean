import Distribution.examples.features.xor.basicfunctionality.xor_basic.Replay.secrecybroken
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xorbasic.secrecybroken` of `examples/features/xor/basicfunctionality/xor-basic.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor_basic.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xorbasic.deep _root_.xorbasic.secrecybroken.deep :=
  xorbasic.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor_basic.secrecybroken.fails via xorbasic.Replay.refutation
