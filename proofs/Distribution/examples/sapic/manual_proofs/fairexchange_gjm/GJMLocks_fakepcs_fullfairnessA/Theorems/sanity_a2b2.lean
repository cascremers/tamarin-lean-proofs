import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.GjmFakepcsFullfairnessASanityA2B2Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.sanity_a2b2` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_fullfairnessA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.sanity_a2b2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.sanity_a2b2.deep :=
  GJMLocks.Replay.sanity_a2b2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.sanity_a2b2.holds via GJMLocks.Replay.sanity_a2b2_proof
