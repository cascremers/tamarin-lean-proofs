import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Proofs
import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLookupDestructorProgress.value_preserved` of `examples/regression/trace/sapic-lookup-destructor-progress.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress.value_preserved.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLookupDestructorProgress.deep _root_.SapicLookupDestructorProgress.value_preserved.deep :=
  SapicLookupDestructorProgress.value_preserved.semantics_iff.2 SapicLookupDestructorProgress.value_preserved_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_lookup_destructor_progress.value_preserved.holds via SapicLookupDestructorProgress.value_preserved_proof
