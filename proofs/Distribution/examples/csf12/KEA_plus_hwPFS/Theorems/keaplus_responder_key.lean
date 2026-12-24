import Distribution.examples.csf12.KEA_plus_hwPFS.Replay.keaplus_responder_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEA_plus_hwPFS.keaplus_responder_key` of `examples/csf12/KEA_plus_hwPFS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KEA_plus_hwPFS.keaplus_responder_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEA_plus_hwPFS.deep _root_.KEA_plus_hwPFS.keaplus_responder_key.deep :=
  KEA_plus_hwPFS.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KEA_plus_hwPFS.keaplus_responder_key.fails via KEA_plus_hwPFS.Replay.refutation
