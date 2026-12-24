import Distribution.examples.csf12.UM_eCK_noKCI.Replay.eCK_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_eCK_noKCI.eCK_initiator_key` of `examples/csf12/UM_eCK_noKCI.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.UM_eCK_noKCI.eCK_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_eCK_noKCI.deep _root_.UM_eCK_noKCI.eCK_initiator_key.deep :=
  UM_eCK_noKCI.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.UM_eCK_noKCI.eCK_initiator_key.fails via UM_eCK_noKCI.Replay.refutation
