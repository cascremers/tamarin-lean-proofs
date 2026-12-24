import Distribution.examples.features.xor.basicfunctionality.xor2.Replay.secrecybroken
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xor2.secrecybroken` of `examples/features/xor/basicfunctionality/xor2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor2.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor2.deep _root_.xor2.secrecybroken.deep :=
  xor2.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor2.secrecybroken.fails via xor2.Replay.refutation
