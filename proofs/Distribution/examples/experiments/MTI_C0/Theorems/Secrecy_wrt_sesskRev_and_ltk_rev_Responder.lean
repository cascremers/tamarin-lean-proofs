import Distribution.examples.experiments.MTI_C0.Replay.Secrecy_wrt_sesskRev_and_ltk_rev_Responder
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MTI_C0.Secrecy_wrt_sesskRev_and_ltk_rev_Responder` of `examples/experiments/MTI_C0.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.MTI_C0.Secrecy_wrt_sesskRev_and_ltk_rev_Responder.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MTI_C0.deep _root_.MTI_C0.Secrecy_wrt_sesskRev_and_ltk_rev_Responder.deep :=
  MTI_C0.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.MTI_C0.Secrecy_wrt_sesskRev_and_ltk_rev_Responder.fails via MTI_C0.Replay.refutation
