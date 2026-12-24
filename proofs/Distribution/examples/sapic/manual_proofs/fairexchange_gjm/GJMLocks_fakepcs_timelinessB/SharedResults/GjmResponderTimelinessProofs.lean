import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmResponderTimelinessProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmResponderTimelinessProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `GJMLocks.timelinessB` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_timelinessB.spthy` holds in Tamarin's trace semantics. -/
theorem GJMLocks.timelinessB.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV GJMLocks.deep GJMLocks.timelinessB.deep :=
  GJMLocks.timelinessB.semantics_iff.2 GJMLocks.timelinessB_proof
#semantics_holds_axioms GJMLocks.timelinessB.holds via GJMLocks.timelinessB_proof
