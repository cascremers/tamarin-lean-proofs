import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.SnegRecurse` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SnegRecurse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.SnegRecurse.deep :=
  NumberSubtermTests.pair_below
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SnegRecurse.holds via NumberSubtermTests.pair_below
