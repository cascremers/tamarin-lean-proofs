import Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.Replay.read_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicUnlockedLookup.read_reachable` of `examples/regression/trace/soundness-sapic-unlocked-lookup.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.read_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicUnlockedLookup.deep _root_.SoundnessSapicUnlockedLookup.read_reachable.deep :=
  SoundnessSapicUnlockedLookup.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.read_reachable.holds via SoundnessSapicUnlockedLookup.Replay.proof
