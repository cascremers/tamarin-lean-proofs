import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.Sinvalid` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.Sinvalid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.Sinvalid.deep :=
  NumberSubtermTests.public_atom
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.Sinvalid.holds via NumberSubtermTests.public_atom
