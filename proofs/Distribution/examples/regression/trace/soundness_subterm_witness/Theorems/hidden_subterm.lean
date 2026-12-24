import Distribution.examples.regression.trace.soundness_subterm_witness.BeyondSoundnessSubtermWitnessProofs
import Distribution.examples.regression.trace.soundness_subterm_witness.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSubtermWitness.hidden_subterm` of `examples/regression/trace/soundness-subterm-witness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_subterm.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.hidden_subterm.deep :=
  SoundnessSubtermWitness.hidden_subterm.semantics_iff.2 SoundnessSubtermWitness.hidden_subterm_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_subterm.holds via SoundnessSubtermWitness.hidden_subterm_proof
