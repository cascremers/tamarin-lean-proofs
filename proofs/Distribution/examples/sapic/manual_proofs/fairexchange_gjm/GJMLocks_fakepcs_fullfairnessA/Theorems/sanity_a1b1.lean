import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.GjmFakepcsFullfairnessASanityA1B1Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.sanity_a1b1` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_fakepcs_fullfairnessA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.sanity_a1b1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.sanity_a1b1.deep :=
  GJMLocks.Replay.sanity_a1b1_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.sanity_a1b1.holds via GJMLocks.Replay.sanity_a1b1_proof
