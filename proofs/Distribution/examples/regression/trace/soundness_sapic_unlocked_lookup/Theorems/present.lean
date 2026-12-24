import Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.Proofs
import Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicUnlockedLookup.present` of `examples/regression/trace/soundness-sapic-unlocked-lookup.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.present.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicUnlockedLookup.deep _root_.SoundnessSapicUnlockedLookup.present.deep :=
  SoundnessSapicUnlockedLookup.present.semantics_iff.2 SoundnessSapicUnlockedLookup.present_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.present.holds via SoundnessSapicUnlockedLookup.present_proof
