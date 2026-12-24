import Distribution.examples.csf17.counter_protocol.CounterProtocolInjProofs
import Distribution.examples.csf17.counter_protocol.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter_example.injectivity` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.injectivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.injectivity.deep :=
  counter_example.injectivity.semantics_iff.2 counter_example.Proofs.injectivity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.injectivity.holds via counter_example.Proofs.injectivity_proof
