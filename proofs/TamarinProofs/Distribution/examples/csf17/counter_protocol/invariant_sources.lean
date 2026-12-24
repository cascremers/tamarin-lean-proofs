import Distribution.examples.csf17.counter_protocol.CounterProtocolProofs
import Generated.Correspondence.Distribution.examples.csf17.counter_protocol.Theory
import TamarinDyLean.SemanticsHolds

/-- `counter_example.invariant_sources` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.invariant_sources.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.invariant_sources.deep :=
  counter_example.invariant_sources.semantics_iff.2 counter_example.Proofs.invariantSources
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.invariant_sources.holds via counter_example.Proofs.invariantSources
