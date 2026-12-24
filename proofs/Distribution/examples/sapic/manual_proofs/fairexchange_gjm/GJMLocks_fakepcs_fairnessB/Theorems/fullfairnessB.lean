import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.GjmFairnessBResponderFairnessProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.fullfairnessB` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_fairnessB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.fullfairnessB.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.fullfairnessB.deep :=
  GJMLocks.fullfairnessB.semantics_iff.2 GJMLocks.fullfairnessB_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.fullfairnessB.holds via GJMLocks.fullfairnessB_proof
