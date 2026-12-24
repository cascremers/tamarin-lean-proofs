import Distribution.examples.features.xor.basicfunctionality.xor0.Replay.crworks
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `xor0.crworks` of `examples/features/xor/basicfunctionality/xor0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor0.crworks.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor0.deep _root_.xor0.crworks.deep :=
  xor0.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor0.crworks.holds via xor0.Replay.proof
