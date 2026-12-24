import Distribution.examples.regression.trace.nat_subterm_sorts.Proofs
import Distribution.examples.regression.trace.nat_subterm_sorts.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NatSubtermSorts.hash_is_smaller` of `examples/regression/trace/nat-subterm-sorts.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.hash_is_smaller.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NatSubtermSorts.deep _root_.NatSubtermSorts.hash_is_smaller.deep :=
  fun h => NatSubtermSorts.hash_is_smaller_refutation (NatSubtermSorts.hash_is_smaller.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.nat_subterm_sorts.hash_is_smaller.fails via NatSubtermSorts.hash_is_smaller_refutation
