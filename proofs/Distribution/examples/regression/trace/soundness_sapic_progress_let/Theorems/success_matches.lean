import Distribution.examples.regression.trace.soundness_sapic_progress_let.Proofs
import Distribution.examples.regression.trace.soundness_sapic_progress_let.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicProgressLet.success_matches` of `examples/regression/trace/soundness-sapic-progress-let.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.success_matches.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicProgressLet.deep _root_.SoundnessSapicProgressLet.success_matches.deep :=
  SoundnessSapicProgressLet.success_matches.semantics_iff.2 SoundnessSapicProgressLet.success_matches_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.success_matches.holds via SoundnessSapicProgressLet.success_matches_proof
