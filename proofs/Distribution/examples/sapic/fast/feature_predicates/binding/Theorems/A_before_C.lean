import Distribution.examples.sapic.fast.feature_predicates.binding.Proofs
import Distribution.examples.sapic.fast.feature_predicates.binding.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PredicatesBinding.A_before_C` of `examples/sapic/fast/feature-predicates/binding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.binding.A_before_C.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PredicatesBinding.deep _root_.PredicatesBinding.A_before_C.deep :=
  PredicatesBinding.A_before_C.semantics_iff.2 PredicatesBinding.A_before_C_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.binding.A_before_C.holds via PredicatesBinding.A_before_C_proof
