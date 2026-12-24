import Distribution.examples.features.xor.basicfunctionality.xor1.Replay.secrecybroken
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xor1.secrecybroken` of `examples/features/xor/basicfunctionality/xor1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor1.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor1.deep _root_.xor1.secrecybroken.deep :=
  xor1.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor1.secrecybroken.fails via xor1.Replay.refutation
