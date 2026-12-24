import Distribution.examples.regression.trace.soundness_subterm_witness.BeyondSoundnessSubtermWitnessProofs
import Distribution.examples.regression.trace.soundness_subterm_witness.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSubtermWitness.hidden_nested_subterm` of `examples/regression/trace/soundness-subterm-witness.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_nested_subterm.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.hidden_nested_subterm.deep :=
  fun h => SoundnessSubtermWitness.hidden_nested_subterm_proof (SoundnessSubtermWitness.hidden_nested_subterm.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_nested_subterm.fails via SoundnessSubtermWitness.hidden_nested_subterm_proof
