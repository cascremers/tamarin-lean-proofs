import Distribution.examples.sapic.fast.feature_progress.mini3.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini3.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini3.A_once` of `examples/sapic/fast/feature-progress/mini3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini3.A_once.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini3.deep _root_.mini3.A_once.deep :=
  mini3.A_once.semantics_iff.2 mini3.A_once_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini3.A_once.holds via mini3.A_once_proof
