import Distribution.examples.sapic.fast.feature_progress.mini2.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini2.A_impossible` of `examples/sapic/fast/feature-progress/mini2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini2.A_impossible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini2.deep _root_.mini2.A_impossible.deep :=
  mini2.A_impossible.semantics_iff.2 mini2.A_impossible_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini2.A_impossible.holds via mini2.A_impossible_proof
