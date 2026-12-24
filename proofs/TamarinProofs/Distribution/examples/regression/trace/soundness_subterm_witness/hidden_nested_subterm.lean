import Generated.SemanticResults.Distribution.examples.regression.trace.soundness_subterm_witness.BeyondSoundnessSubtermWitnessProofs

theorem TamarinProofs.Distribution.examples.regression.trace.soundness_subterm_witness.hidden_nested_subterm.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSubtermWitness.deep _root_.SoundnessSubtermWitness.hidden_nested_subterm.deep :=
  _root_.SoundnessSubtermWitness.hidden_nested_subterm.fails
