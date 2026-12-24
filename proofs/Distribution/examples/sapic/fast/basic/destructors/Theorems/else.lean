import Distribution.examples.sapic.fast.basic.destructors.Replay.else
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Destructors.else` of `examples/sapic/fast/basic/destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.destructors.else.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Destructors.deep _root_.Destructors.else.deep :=
  Destructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.destructors.else.holds via Destructors.Replay.proof
