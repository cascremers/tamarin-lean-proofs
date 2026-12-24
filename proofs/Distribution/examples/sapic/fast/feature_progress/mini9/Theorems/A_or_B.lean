import Distribution.examples.sapic.fast.feature_progress.mini9.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini9.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini9.A_or_B` of `examples/sapic/fast/feature-progress/mini9.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini9.A_or_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini9.deep _root_.mini9.A_or_B.deep :=
  mini9.A_or_B.semantics_iff.2 mini9.A_or_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini9.A_or_B.holds via mini9.A_or_B_proof
