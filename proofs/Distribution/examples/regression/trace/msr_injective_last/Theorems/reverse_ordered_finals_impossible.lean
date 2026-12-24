import Distribution.examples.regression.trace.msr_injective_last.Proofs
import Distribution.examples.regression.trace.msr_injective_last.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.reverse_ordered_finals_impossible` of `examples/regression/trace/msr-injective-last.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.reverse_ordered_finals_impossible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.reverse_ordered_finals_impossible.deep :=
  InjectiveLast.reverse_ordered_finals_impossible.semantics_iff.2 InjectiveLast.reverse_ordered_finals_impossible_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.reverse_ordered_finals_impossible.holds via InjectiveLast.reverse_ordered_finals_impossible_proof
