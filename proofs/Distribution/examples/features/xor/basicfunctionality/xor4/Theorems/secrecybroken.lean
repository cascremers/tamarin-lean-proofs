import Distribution.examples.features.xor.basicfunctionality.xor4.Replay.secrecybroken
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xor4.secrecybroken` of `examples/features/xor/basicfunctionality/xor4.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor4.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor4.deep _root_.xor4.secrecybroken.deep :=
  xor4.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor4.secrecybroken.fails via xor4.Replay.refutation
