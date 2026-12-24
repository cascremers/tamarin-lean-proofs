import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.arityOneDeduction` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.arityOneDeduction.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.arityOneDeduction.deep :=
  NumberSubtermTests.hash_below
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.arityOneDeduction.holds via NumberSubtermTests.hash_below
