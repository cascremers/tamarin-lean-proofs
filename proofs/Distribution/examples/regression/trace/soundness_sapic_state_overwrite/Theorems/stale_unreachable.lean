import Distribution.examples.regression.trace.soundness_sapic_state_overwrite.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_overwrite.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateOverwrite.stale_unreachable` of `examples/regression/trace/soundness-sapic-state-overwrite.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_overwrite.stale_unreachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateOverwrite.deep _root_.SoundnessSapicStateOverwrite.stale_unreachable.deep :=
  SoundnessSapicStateOverwrite.stale_unreachable.semantics_iff.2 SoundnessSapicStateOverwrite.stale_unreachable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_overwrite.stale_unreachable.holds via SoundnessSapicStateOverwrite.stale_unreachable_proof
