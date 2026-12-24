import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.GjmFairnessBInitiatorFairnessProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.fullfairnessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_fairnessB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.fullfairnessA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.fullfairnessA.deep :=
  GJMLocks.fullfairnessA.semantics_iff.2 GJMLocks.fullfairnessA_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.fullfairnessA.holds via GJMLocks.fullfairnessA_proof
