import Distribution.examples.regression.trace.soundness_subterm_witness.RegSoundnessSubtermWitnessProofs
import Generated.Correspondence.Distribution.examples.regression.trace.soundness_subterm_witness.Theory
import TamarinDyLean.SemanticsHolds

/-- `SoundnessSubtermWitness.absent_subterm` of `examples/regression/trace/soundness-subterm-witness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.absent_subterm.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.absent_subterm.deep :=
  SoundnessSubtermWitness.absent_subterm.semantics_iff.2 SoundnessSubtermWitness.absent_subterm_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.absent_subterm.holds via SoundnessSubtermWitness.absent_subterm_proof
