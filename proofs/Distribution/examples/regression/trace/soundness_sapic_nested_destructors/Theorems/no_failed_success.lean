import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Proofs
import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructors.no_failed_success` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.no_failed_success.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.no_failed_success.deep :=
  SoundnessSapicNestedDestructors.no_failed_success.semantics_iff.2 SoundnessSapicNestedDestructors.no_failed_success_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.no_failed_success.holds via SoundnessSapicNestedDestructors.no_failed_success_proof
