import Distribution.examples.features.xor.basicfunctionality.xor5.Replay.secrecybroken
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xor5.secrecybroken` of `examples/features/xor/basicfunctionality/xor5.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor5.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor5.deep _root_.xor5.secrecybroken.deep :=
  xor5.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor5.secrecybroken.fails via xor5.Replay.refutation
