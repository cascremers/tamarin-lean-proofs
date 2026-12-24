import Distribution.examples.csf17.counter_protocol.CounterProtocolProofs
import Distribution.examples.csf17.counter_protocol.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter_example.nonces_unique` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.nonces_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.nonces_unique.deep :=
  counter_example.nonces_unique.semantics_iff.2 counter_example.Proofs.noncesUnique
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.nonces_unique.holds via counter_example.Proofs.noncesUnique
