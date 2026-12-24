import Distribution.examples.sapic.fast.basic.destructors.Replay.main
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Destructors.main` of `examples/sapic/fast/basic/destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.destructors.main.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Destructors.deep _root_.Destructors.main.deep :=
  Destructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.destructors.main.holds via Destructors.Replay.proof
