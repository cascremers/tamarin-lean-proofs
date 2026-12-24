import Distribution.examples.regression.trace.msr_injective_last.Proofs
import Distribution.examples.regression.trace.msr_injective_last.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.incompatible_final_arguments` of `examples/regression/trace/msr-injective-last.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.incompatible_final_arguments.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.incompatible_final_arguments.deep :=
  InjectiveLast.incompatible_final_arguments.semantics_iff.2 InjectiveLast.incompatible_final_arguments_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.incompatible_final_arguments.holds via InjectiveLast.incompatible_final_arguments_proof
