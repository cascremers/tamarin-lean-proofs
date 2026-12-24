import Distribution.examples.sapic.fast.feature_progress.mini5.Replay.C_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini5.C_possible` of `examples/sapic/fast/feature-progress/mini5.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini5.C_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini5.deep _root_.mini5.C_possible.deep :=
  mini5.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini5.C_possible.holds via mini5.Replay.proof
