import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.SnegACRecurse` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SnegACRecurse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.SnegACRecurse.deep :=
  NumberSubtermTests.bag_below
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SnegACRecurse.holds via NumberSubtermTests.bag_below
