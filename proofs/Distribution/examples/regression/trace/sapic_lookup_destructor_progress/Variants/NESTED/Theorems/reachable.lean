import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Variants.NESTED.Replay.reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLookupDestructorProgress_NESTED.reachable` of `examples/regression/trace/sapic-lookup-destructor-progress+NESTED.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_NESTED.reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLookupDestructorProgress_NESTED.deep _root_.SapicLookupDestructorProgress_NESTED.reachable.deep :=
  SapicLookupDestructorProgress_NESTED.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_NESTED.reachable.holds via SapicLookupDestructorProgress_NESTED.Replay.proof
