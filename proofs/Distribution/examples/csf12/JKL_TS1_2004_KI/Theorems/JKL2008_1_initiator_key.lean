import Distribution.examples.csf12.JKL_TS1_2004_KI.Replay.JKL2008_1_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JKL_TS1_2004_KI.JKL2008_1_initiator_key` of `examples/csf12/JKL_TS1_2004_KI.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.JKL_TS1_2004_KI.JKL2008_1_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JKL_TS1_2004_KI.deep _root_.JKL_TS1_2004_KI.JKL2008_1_initiator_key.deep :=
  JKL_TS1_2004_KI.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.JKL_TS1_2004_KI.JKL2008_1_initiator_key.fails via JKL_TS1_2004_KI.Replay.refutation
