import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.SapicGjmA2b2Proofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.SapicGjmA2b2Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `GJMLocks.timelinessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_a2b2.spthy`, `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_a3b3.spthy`, `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_fullfairnessA.spthy` holds in Tamarin's trace semantics. -/
theorem GJMLocks.timelinessA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV GJMLocks.deep GJMLocks.timelinessA.deep :=
  GJMLocks.timelinessA.semantics_iff.2 GJMLocks.timelinessA_proof
#semantics_holds_axioms GJMLocks.timelinessA.holds via GJMLocks.timelinessA_proof
