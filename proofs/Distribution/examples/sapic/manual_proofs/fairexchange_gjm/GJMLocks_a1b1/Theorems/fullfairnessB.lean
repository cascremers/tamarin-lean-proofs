import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.GjmA1b1FullfairnessBProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.fullfairnessB` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_a1b1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.fullfairnessB.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.fullfairnessB.deep :=
  GJMLocks.Replay.At43.Claim1.fullfairnessB_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.fullfairnessB.fails via GJMLocks.Replay.At43.Claim1.fullfairnessB_refutation
