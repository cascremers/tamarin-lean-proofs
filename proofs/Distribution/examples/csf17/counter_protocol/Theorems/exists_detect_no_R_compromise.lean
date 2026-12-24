import Distribution.examples.csf17.counter_protocol.Replay.exists_detect_no_R_compromise
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter_example.exists_detect_no_R_compromise` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.exists_detect_no_R_compromise.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.exists_detect_no_R_compromise.deep :=
  counter_example.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.exists_detect_no_R_compromise.holds via counter_example.Replay.proof
