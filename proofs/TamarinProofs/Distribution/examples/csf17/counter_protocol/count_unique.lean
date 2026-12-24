import Distribution.examples.csf17.counter_protocol.CounterProtocolCountProofs
import Generated.Correspondence.Distribution.examples.csf17.counter_protocol.Theory
import TamarinDyLean.SemanticsHolds

/-- `counter_example.count_unique` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.count_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.count_unique.deep :=
  counter_example.count_unique.semantics_iff.2 counter_example.Proofs.count_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.count_unique.holds via counter_example.Proofs.count_unique_proof
