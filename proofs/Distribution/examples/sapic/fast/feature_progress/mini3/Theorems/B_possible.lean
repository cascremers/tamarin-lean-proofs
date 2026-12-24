import Distribution.examples.sapic.fast.feature_progress.mini3.Replay.B_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini3.B_possible` of `examples/sapic/fast/feature-progress/mini3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini3.B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini3.deep _root_.mini3.B_possible.deep :=
  mini3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini3.B_possible.holds via mini3.Replay.proof
