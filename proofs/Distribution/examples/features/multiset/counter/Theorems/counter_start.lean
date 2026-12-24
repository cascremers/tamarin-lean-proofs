import Distribution.examples.features.multiset.counter.MultisetCounterProofs
import Distribution.examples.features.multiset.counter.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter.counter_start` of `examples/features/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.counter.counter_start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.counter_start.deep :=
  counter.counter_start.semantics_iff.2 counter.counter_start_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.counter.counter_start.holds via counter.counter_start_proof
