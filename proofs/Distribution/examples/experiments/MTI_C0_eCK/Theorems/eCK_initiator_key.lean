import Distribution.examples.experiments.MTI_C0_eCK.Replay.eCK_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MTI_C0_eCK.eCK_initiator_key` of `examples/experiments/MTI_C0_eCK.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.MTI_C0_eCK.eCK_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MTI_C0_eCK.deep _root_.MTI_C0_eCK.eCK_initiator_key.deep :=
  MTI_C0_eCK.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.MTI_C0_eCK.eCK_initiator_key.fails via MTI_C0_eCK.Replay.refutation
