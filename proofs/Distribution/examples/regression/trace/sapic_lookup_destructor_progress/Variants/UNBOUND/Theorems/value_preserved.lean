import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Variants.UNBOUND.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLookupDestructorProgress_UNBOUND.value_preserved` of `examples/regression/trace/sapic-lookup-destructor-progress+UNBOUND.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_UNBOUND.value_preserved.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLookupDestructorProgress_UNBOUND.deep _root_.SapicLookupDestructorProgress_UNBOUND.value_preserved.deep :=
  SapicLookupDestructorProgress_UNBOUND.value_preserved_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_UNBOUND.value_preserved.holds via SapicLookupDestructorProgress_UNBOUND.value_preserved_proof
