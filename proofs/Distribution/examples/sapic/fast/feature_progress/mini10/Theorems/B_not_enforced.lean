import Distribution.examples.sapic.fast.feature_progress.mini10.Replay.B_not_enforced
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini10.B_not_enforced` of `examples/sapic/fast/feature-progress/mini10.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini10.B_not_enforced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini10.deep _root_.mini10.B_not_enforced.deep :=
  mini10.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini10.B_not_enforced.holds via mini10.Replay.proof
