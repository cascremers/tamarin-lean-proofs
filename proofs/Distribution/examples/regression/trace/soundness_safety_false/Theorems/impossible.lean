import Distribution.examples.regression.trace.soundness_safety_false.Proofs
import Distribution.examples.regression.trace.soundness_safety_false.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSafetyFalse.impossible` of `examples/regression/trace/soundness-safety-false.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_safety_false.impossible.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSafetyFalse.deep _root_.SoundnessSafetyFalse.impossible.deep :=
  fun h => SoundnessSafetyFalse.impossible_proof (SoundnessSafetyFalse.impossible.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_safety_false.impossible.fails via SoundnessSafetyFalse.impossible_proof
