import Distribution.examples.csf12.KEA_plus_KI_KCI_wPFS.Replay.keaplus_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEA_plus_KI_KCI_wPFS.keaplus_initiator_key` of `examples/csf12/KEA_plus_KI_KCI_wPFS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KEA_plus_KI_KCI_wPFS.keaplus_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEA_plus_KI_KCI_wPFS.deep _root_.KEA_plus_KI_KCI_wPFS.keaplus_initiator_key.deep :=
  KEA_plus_KI_KCI_wPFS.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KEA_plus_KI_KCI_wPFS.keaplus_initiator_key.fails via KEA_plus_KI_KCI_wPFS.Replay.refutation
