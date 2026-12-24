import Distribution.examples.sapic.fast.feature_progress.mini4.Replay.A_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini4.A_possible` of `examples/sapic/fast/feature-progress/mini4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini4.A_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini4.deep _root_.mini4.A_possible.deep :=
  mini4.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini4.A_possible.holds via mini4.Replay.proof
