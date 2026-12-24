import Distribution.examples.csf12.UM_PFS.Replay.wPFS_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_PFS.wPFS_initiator_key` of `examples/csf12/UM_PFS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.UM_PFS.wPFS_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_PFS.deep _root_.UM_PFS.wPFS_initiator_key.deep :=
  UM_PFS.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.UM_PFS.wPFS_initiator_key.fails via UM_PFS.Replay.refutation
