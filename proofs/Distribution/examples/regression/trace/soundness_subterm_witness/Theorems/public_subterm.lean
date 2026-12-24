import Distribution.examples.regression.trace.soundness_subterm_witness.RegSoundnessSubtermWitnessProofs
import Distribution.examples.regression.trace.soundness_subterm_witness.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSubtermWitness.public_subterm` of `examples/regression/trace/soundness-subterm-witness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.public_subterm.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.public_subterm.deep :=
  SoundnessSubtermWitness.public_subterm.semantics_iff.2 SoundnessSubtermWitness.public_subterm_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.public_subterm.holds via SoundnessSubtermWitness.public_subterm_proof
