import Distribution.examples.csf12.UM_eCK.Replay.eCK_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_eCK.eCK_initiator_key` of `examples/csf12/UM_eCK.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.UM_eCK.eCK_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_eCK.deep _root_.UM_eCK.eCK_initiator_key.deep :=
  UM_eCK.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.UM_eCK.eCK_initiator_key.fails via UM_eCK.Replay.refutation
