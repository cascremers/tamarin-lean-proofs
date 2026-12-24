import Distribution.examples.regression.trace.soundness_sapic_state_alias.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_alias.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateAlias.stored_value` of `examples/regression/trace/soundness-sapic-state-alias.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_alias.stored_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateAlias.deep _root_.SoundnessSapicStateAlias.stored_value.deep :=
  SoundnessSapicStateAlias.stored_value.semantics_iff.2 SoundnessSapicStateAlias.stored_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_alias.stored_value.holds via SoundnessSapicStateAlias.stored_value_proof
