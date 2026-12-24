import Distribution.examples.features.xor.basicfunctionality.xor3.Replay.secrecybroken
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xor3.secrecybroken` of `examples/features/xor/basicfunctionality/xor3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor3.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor3.deep _root_.xor3.secrecybroken.deep :=
  xor3.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor3.secrecybroken.fails via xor3.Replay.refutation
