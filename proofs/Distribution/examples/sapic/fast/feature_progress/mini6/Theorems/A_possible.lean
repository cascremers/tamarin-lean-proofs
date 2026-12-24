import Distribution.examples.sapic.fast.feature_progress.mini6.Replay.A_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini6.A_possible` of `examples/sapic/fast/feature-progress/mini6.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini6.A_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini6.deep _root_.mini6.A_possible.deep :=
  mini6.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini6.A_possible.holds via mini6.Replay.proof
