import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmTimelinessBInitiatorFairnessProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.fullfairnessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_timelinessB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.fullfairnessA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.fullfairnessA.deep :=
  GJMLocks.fullfairnessA.semantics_iff.2 GJMLocks.fullfairnessA_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.fullfairnessA.holds via GJMLocks.fullfairnessA_proof
