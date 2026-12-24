import Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.Proofs
import Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicUnlockedLookup.stored_value` of `examples/regression/trace/soundness-sapic-unlocked-lookup.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.stored_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicUnlockedLookup.deep _root_.SoundnessSapicUnlockedLookup.stored_value.deep :=
  SoundnessSapicUnlockedLookup.stored_value.semantics_iff.2 SoundnessSapicUnlockedLookup.stored_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.stored_value.holds via SoundnessSapicUnlockedLookup.stored_value_proof
