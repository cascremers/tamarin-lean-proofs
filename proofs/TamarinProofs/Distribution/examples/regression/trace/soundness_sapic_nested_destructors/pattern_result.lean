import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Proofs
import Generated.Correspondence.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Theory
import TamarinDyLean.SemanticsHolds

/-- `SoundnessSapicNestedDestructors.pattern_result` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.pattern_result.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.pattern_result.deep :=
  SoundnessSapicNestedDestructors.pattern_result.semantics_iff.2 SoundnessSapicNestedDestructors.pattern_result_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.pattern_result.holds via SoundnessSapicNestedDestructors.pattern_result_proof
