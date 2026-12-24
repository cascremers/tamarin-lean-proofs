import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.GjmA1b1FullfairnessAProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.fullfairnessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_a1b1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.fullfairnessA.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.fullfairnessA.deep :=
  GJMLocks.Replay.At38.Claim1.fullfairnessA_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.fullfairnessA.fails via GJMLocks.Replay.At38.Claim1.fullfairnessA_refutation
