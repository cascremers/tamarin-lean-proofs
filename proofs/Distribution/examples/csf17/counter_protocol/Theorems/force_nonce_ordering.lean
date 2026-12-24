import Distribution.examples.csf17.counter_protocol.CounterProtocolDYProofs
import Distribution.examples.csf17.counter_protocol.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter_example.force_nonce_ordering` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.force_nonce_ordering.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.force_nonce_ordering.deep :=
  counter_example.force_nonce_ordering.semantics_iff.2 counter_example.force_nonce_ordering_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.force_nonce_ordering.holds via counter_example.force_nonce_ordering_proof
