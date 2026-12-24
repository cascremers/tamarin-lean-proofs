import Distribution.examples.sapic.fast.feature_progress.mini1.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini1.B_impossible` of `examples/sapic/fast/feature-progress/mini1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini1.B_impossible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini1.deep _root_.mini1.B_impossible.deep :=
  mini1.B_impossible.semantics_iff.2 mini1.B_impossible_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini1.B_impossible.holds via mini1.B_impossible_proof
