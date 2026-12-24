import Distribution.examples.csf12.UM_wPFS.Proofs
import Distribution.examples.csf12.UM_wPFS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_wPFS.wPFS_initiator_key` of `examples/csf12/UM_wPFS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.UM_wPFS.wPFS_initiator_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_wPFS.deep _root_.UM_wPFS.wPFS_initiator_key.deep :=
  UM_wPFS.wPFS_initiator_key.semantics_iff.2 UM_wPFS.wPFS_initiator_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.UM_wPFS.wPFS_initiator_key.holds via UM_wPFS.wPFS_initiator_key_proof
