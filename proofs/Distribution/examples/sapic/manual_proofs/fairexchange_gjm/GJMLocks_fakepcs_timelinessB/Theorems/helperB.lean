import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmResolveOriginProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.helperB` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_timelinessB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.helperB.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.helperB.deep :=
  GJMLocks.helperB.semantics_iff.2 GJMLocks.helperB_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.helperB.holds via GJMLocks.helperB_proof
