import Distribution.examples.sapic.fast.feature_progress.mini2.Replay.B_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini2.B_possible` of `examples/sapic/fast/feature-progress/mini2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini2.B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini2.deep _root_.mini2.B_possible.deep :=
  mini2.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini2.B_possible.holds via mini2.Replay.proof
