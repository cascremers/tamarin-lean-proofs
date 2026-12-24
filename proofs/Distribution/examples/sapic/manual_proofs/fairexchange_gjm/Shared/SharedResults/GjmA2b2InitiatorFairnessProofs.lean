import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmA2b2InitiatorFairnessProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmA2b2InitiatorFairnessProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `GJMLocks.fullfairnessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_a2b2.spthy`, `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_a3b3.spthy`, `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_fullfairnessA.spthy` holds in Tamarin's trace semantics. -/
theorem GJMLocks.fullfairnessA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV GJMLocks.deep GJMLocks.fullfairnessA.deep :=
  GJMLocks.fullfairnessA.semantics_iff.2 GJMLocks.fullfairnessA_proof
#semantics_holds_axioms GJMLocks.fullfairnessA.holds via GJMLocks.fullfairnessA_proof
