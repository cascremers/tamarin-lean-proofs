import Distribution.examples.features.multiset.counter.MultisetCounterProofs
import Distribution.examples.features.multiset.counter.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter.counters_linear_order` of `examples/features/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.counter.counters_linear_order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.counters_linear_order.deep :=
  counter.counters_linear_order.semantics_iff.2 counter.counters_linear_order_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.counter.counters_linear_order.holds via counter.counters_linear_order_proof
