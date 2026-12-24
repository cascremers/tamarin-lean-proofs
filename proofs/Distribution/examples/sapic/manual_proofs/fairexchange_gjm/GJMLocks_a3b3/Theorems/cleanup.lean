import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a3b3.GjmA3b3CleanupProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.cleanup` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_a3b3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a3b3.cleanup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.cleanup.deep :=
  GJMLocks.cleanup_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a3b3.cleanup.holds via GJMLocks.cleanup_proof
