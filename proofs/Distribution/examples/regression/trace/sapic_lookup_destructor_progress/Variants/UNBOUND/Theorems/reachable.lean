import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Variants.UNBOUND.Replay.reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLookupDestructorProgress_UNBOUND.reachable` of `examples/regression/trace/sapic-lookup-destructor-progress+UNBOUND.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_UNBOUND.reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLookupDestructorProgress_UNBOUND.deep _root_.SapicLookupDestructorProgress_UNBOUND.reachable.deep :=
  SapicLookupDestructorProgress_UNBOUND.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_UNBOUND.reachable.holds via SapicLookupDestructorProgress_UNBOUND.Replay.proof
