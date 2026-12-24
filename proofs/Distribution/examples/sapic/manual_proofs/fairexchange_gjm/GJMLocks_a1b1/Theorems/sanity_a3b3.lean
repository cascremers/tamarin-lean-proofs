import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.GjmA1b1SanityA3B3Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.sanity_a3b3` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_a1b1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.sanity_a3b3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.sanity_a3b3.deep :=
  GJMLocks.Replay.sanity_a3b3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.sanity_a3b3.holds via GJMLocks.Replay.sanity_a3b3_proof
