import Distribution.examples.sapic.fast.feature_progress.mini5.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini5.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini5.B_impossible` of `examples/sapic/fast/feature-progress/mini5.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini5.B_impossible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini5.deep _root_.mini5.B_impossible.deep :=
  mini5.B_impossible.semantics_iff.2 mini5.B_impossible_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini5.B_impossible.holds via mini5.B_impossible_proof
