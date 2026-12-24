import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Proofs
import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructors.siblings_result` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.siblings_result.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.siblings_result.deep :=
  SoundnessSapicNestedDestructors.siblings_result.semantics_iff.2 SoundnessSapicNestedDestructors.siblings_result_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.siblings_result.holds via SoundnessSapicNestedDestructors.siblings_result_proof
