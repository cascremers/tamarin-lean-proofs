import Distribution.examples.sapic.fast.feature_progress.mini7.Replay.A_B_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini7.A_B_possible` of `examples/sapic/fast/feature-progress/mini7.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini7.A_B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini7.deep _root_.mini7.A_B_possible.deep :=
  mini7.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini7.A_B_possible.holds via mini7.Replay.proof
