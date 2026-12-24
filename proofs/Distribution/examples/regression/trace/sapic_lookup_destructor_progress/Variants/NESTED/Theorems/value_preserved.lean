import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Variants.NESTED.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLookupDestructorProgress_NESTED.value_preserved` of `examples/regression/trace/sapic-lookup-destructor-progress+NESTED.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_NESTED.value_preserved.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLookupDestructorProgress_NESTED.deep _root_.SapicLookupDestructorProgress_NESTED.value_preserved.deep :=
  SapicLookupDestructorProgress_NESTED.value_preserved_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress_NESTED.value_preserved.holds via SapicLookupDestructorProgress_NESTED.value_preserved_proof
