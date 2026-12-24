import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.SRecurse` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SRecurse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.SRecurse.deep :=
  NumberSubtermTests.no_larger_pair
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SRecurse.holds via NumberSubtermTests.no_larger_pair
