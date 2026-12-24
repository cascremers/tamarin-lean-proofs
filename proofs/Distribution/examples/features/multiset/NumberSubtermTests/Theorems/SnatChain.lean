import Distribution.examples.features.multiset.NumberSubtermTests.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NumberSubtermTests.SnatChain` of `examples/features/multiset/NumberSubtermTests.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SnatChain.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NumberSubtermTests.deep _root_.NumberSubtermTests.SnatChain.deep :=
  NumberSubtermTests.nat_chain
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.NumberSubtermTests.SnatChain.holds via NumberSubtermTests.nat_chain
