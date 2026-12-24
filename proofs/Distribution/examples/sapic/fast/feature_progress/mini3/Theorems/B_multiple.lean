import Distribution.examples.sapic.fast.feature_progress.mini3.Replay.B_multiple
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini3.B_multiple` of `examples/sapic/fast/feature-progress/mini3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini3.B_multiple.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini3.deep _root_.mini3.B_multiple.deep :=
  mini3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini3.B_multiple.holds via mini3.Replay.proof
