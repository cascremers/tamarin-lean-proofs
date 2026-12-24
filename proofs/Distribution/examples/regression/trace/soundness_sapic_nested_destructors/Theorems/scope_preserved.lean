import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Proofs
import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructors.scope_preserved` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.scope_preserved.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.scope_preserved.deep :=
  SoundnessSapicNestedDestructors.scope_preserved.semantics_iff.2 SoundnessSapicNestedDestructors.scope_preserved_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.scope_preserved.holds via SoundnessSapicNestedDestructors.scope_preserved_proof
