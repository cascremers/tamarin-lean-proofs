import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Proofs
import Generated.Correspondence.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Theory
import TamarinDyLean.SemanticsHolds

/-- `SoundnessSapicNestedDestructors.matched_result` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.matched_result.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.matched_result.deep :=
  SoundnessSapicNestedDestructors.matched_result.semantics_iff.2 SoundnessSapicNestedDestructors.matched_result_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.matched_result.holds via SoundnessSapicNestedDestructors.matched_result_proof
