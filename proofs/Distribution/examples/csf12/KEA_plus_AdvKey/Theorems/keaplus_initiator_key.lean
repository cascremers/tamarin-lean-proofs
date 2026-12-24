import Distribution.examples.csf12.KEA_plus_AdvKey.Replay.keaplus_initiator_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEA_plus_AdvKey.keaplus_initiator_key` of `examples/csf12/KEA_plus_AdvKey.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KEA_plus_AdvKey.keaplus_initiator_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEA_plus_AdvKey.deep _root_.KEA_plus_AdvKey.keaplus_initiator_key.deep :=
  KEA_plus_AdvKey.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KEA_plus_AdvKey.keaplus_initiator_key.fails via KEA_plus_AdvKey.Replay.refutation
