import Distribution.examples.sapic.fast.feature_progress.mini7.Proofs
import Distribution.examples.sapic.fast.feature_progress.mini7.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mini7.A_forced` of `examples/sapic/fast/feature-progress/mini7.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini7.A_forced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mini7.deep _root_.mini7.A_forced.deep :=
  mini7.A_forced.semantics_iff.2 mini7.A_forced_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_progress.mini7.A_forced.holds via mini7.A_forced_proof
