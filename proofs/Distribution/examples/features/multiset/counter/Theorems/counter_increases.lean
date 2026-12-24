import Distribution.examples.features.multiset.counter.MultisetCounterProofs
import Distribution.examples.features.multiset.counter.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter.counter_increases` of `examples/features/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.counter.counter_increases.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.counter_increases.deep :=
  counter.counter_increases.semantics_iff.2 counter.counter_increases_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.counter.counter_increases.holds via counter.counter_increases_proof
