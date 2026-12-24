import Distribution.examples.sapic.fast.feature_progress.mini6.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini6.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini6.B_impossible` of `examples/sapic/fast/feature-progress/mini6.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini6.B_impossible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini6.deep _root_.mini6.B_impossible.deep :=
  mini6.B_impossible.semantics_iff.2 mini6.B_impossible_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini6.B_impossible.holds via mini6.B_impossible_proof
