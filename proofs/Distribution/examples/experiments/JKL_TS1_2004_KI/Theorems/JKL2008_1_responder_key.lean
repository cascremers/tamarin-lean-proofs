import Distribution.examples.experiments.JKL_TS1_2004_KI.Replay.JKL2008_1_responder_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JKL_TS1_2004.JKL2008_1_responder_key` of `examples/experiments/JKL_TS1_2004-KI.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.JKL_TS1_2004_KI.JKL2008_1_responder_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JKL_TS1_2004.deep _root_.JKL_TS1_2004.JKL2008_1_responder_key.deep :=
  JKL_TS1_2004.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.JKL_TS1_2004_KI.JKL2008_1_responder_key.fails via JKL_TS1_2004.Replay.refutation
