import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.Replay.timelinessA
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GJMLocks.timelinessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_a1b1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.timelinessA.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.timelinessA.deep :=
  GJMLocks.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.timelinessA.fails via GJMLocks.Replay.refutation
