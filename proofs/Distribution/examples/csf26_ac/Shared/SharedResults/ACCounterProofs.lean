import Distribution.examples.csf26_ac.Shared.ACCounterProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACCounter
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACCounterProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `counter.counter_increases` of `examples/csf26-ac/fast/counter.spthy`, `examples/csf26-ac/multiset-UD/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem counter.counter_increases.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV counter.deep counter.counter_increases.deep :=
  counter.counter_increases.semantics_iff.2 counter.counter_increases_proof
#semantics_holds_axioms counter.counter_increases.holds via counter.counter_increases_proof

/-- `counter.counter_start` of `examples/csf26-ac/fast/counter.spthy`, `examples/csf26-ac/multiset-UD/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem counter.counter_start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV counter.deep counter.counter_start.deep :=
  counter.counter_start.semantics_iff.2 counter.counter_start_proof
#semantics_holds_axioms counter.counter_start.holds via counter.counter_start_proof

/-- `counter.counters_linear_order` of `examples/csf26-ac/fast/counter.spthy`, `examples/csf26-ac/multiset-UD/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem counter.counters_linear_order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV counter.deep counter.counters_linear_order.deep :=
  counter.counters_linear_order.semantics_iff.2 counter.counters_linear_order_proof
#semantics_holds_axioms counter.counters_linear_order.holds via counter.counters_linear_order_proof
