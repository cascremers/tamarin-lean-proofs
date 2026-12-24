import Distribution.examples.sapic.fast.feature_progress.mini10.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini10.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini10.A_enforced` of `examples/sapic/fast/feature-progress/mini10.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini10.A_enforced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini10.deep _root_.mini10.A_enforced.deep :=
  mini10.A_enforced.semantics_iff.2 mini10.A_enforced_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini10.A_enforced.holds via mini10.A_enforced_proof
