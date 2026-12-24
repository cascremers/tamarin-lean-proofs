import Distribution.examples.experiments.JKL_TS1_2008_KI_wPFS.Replay.JKL2008_2_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JKL_TS1_2008.JKL2008_2_initiator_key` of `examples/experiments/JKL_TS1_2008-KI_wPFS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.JKL_TS1_2008_KI_wPFS.JKL2008_2_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JKL_TS1_2008.deep _root_.JKL_TS1_2008.JKL2008_2_initiator_key.deep :=
  JKL_TS1_2008.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.JKL_TS1_2008_KI_wPFS.JKL2008_2_initiator_key.fails via JKL_TS1_2008.Replay.refutation
