import Distribution.examples.sapic.fast.feature_progress.mini8.Replay.B_not_enforced
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini8.B_not_enforced` of `examples/sapic/fast/feature-progress/mini8.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini8.B_not_enforced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini8.deep _root_.mini8.B_not_enforced.deep :=
  mini8.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini8.B_not_enforced.holds via mini8.Replay.proof
