import Distribution.examples.regression.trace.soundness_subterm_witness.RegSoundnessSubtermWitnessProofs
import Distribution.examples.regression.trace.soundness_subterm_witness.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSubtermWitness.opaque_subterm` of `examples/regression/trace/soundness-subterm-witness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.opaque_subterm.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.opaque_subterm.deep :=
  SoundnessSubtermWitness.opaque_subterm.semantics_iff.2 SoundnessSubtermWitness.opaque_subterm_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.opaque_subterm.holds via SoundnessSubtermWitness.opaque_subterm_proof
