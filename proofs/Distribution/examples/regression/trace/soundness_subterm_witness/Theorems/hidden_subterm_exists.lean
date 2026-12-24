import Distribution.examples.regression.trace.soundness_subterm_witness.BeyondSoundnessSubtermWitnessProofs
import Distribution.examples.regression.trace.soundness_subterm_witness.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSubtermWitness.hidden_subterm_exists` of `examples/regression/trace/soundness-subterm-witness.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_subterm_exists.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.hidden_subterm_exists.deep :=
  fun h => SoundnessSubtermWitness.hidden_subterm_exists_proof (SoundnessSubtermWitness.hidden_subterm_exists.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_subterm_exists.fails via SoundnessSubtermWitness.hidden_subterm_exists_proof
