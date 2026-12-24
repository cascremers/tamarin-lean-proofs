import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_a2b2.GjmFakepcsA2b2CleanupProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.cleanup` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_a2b2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_a2b2.cleanup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.cleanup.deep :=
  GJMLocks.cleanupChecked
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_a2b2.cleanup.holds via GJMLocks.cleanupChecked
