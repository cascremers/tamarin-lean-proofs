import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Replay.reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLookupDestructorProgress.reachable` of `examples/regression/trace/sapic-lookup-destructor-progress.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress.reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLookupDestructorProgress.deep _root_.SapicLookupDestructorProgress.reachable.deep :=
  SapicLookupDestructorProgress.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress.reachable.holds via SapicLookupDestructorProgress.Replay.proof
