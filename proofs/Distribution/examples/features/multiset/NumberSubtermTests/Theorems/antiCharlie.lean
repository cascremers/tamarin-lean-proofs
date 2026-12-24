import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.antiCharlie` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.antiCharlie.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.antiCharlie.deep :=
  NumberSubtermTests.nat_antisymm
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.antiCharlie.holds via NumberSubtermTests.nat_antisymm
