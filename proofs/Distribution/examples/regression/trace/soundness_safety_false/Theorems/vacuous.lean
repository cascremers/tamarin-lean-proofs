import Distribution.examples.regression.trace.soundness_safety_false.Proofs
import Distribution.examples.regression.trace.soundness_safety_false.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSafetyFalse.vacuous` of `examples/regression/trace/soundness-safety-false.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_safety_false.vacuous.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSafetyFalse.deep _root_.SoundnessSafetyFalse.vacuous.deep :=
  SoundnessSafetyFalse.vacuous.semantics_iff.2 SoundnessSafetyFalse.vacuous_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_safety_false.vacuous.holds via SoundnessSafetyFalse.vacuous_proof
