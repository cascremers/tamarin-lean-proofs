import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.SACRecurse` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SACRecurse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.SACRecurse.deep :=
  NumberSubtermTests.no_larger_bag
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SACRecurse.holds via NumberSubtermTests.no_larger_bag
