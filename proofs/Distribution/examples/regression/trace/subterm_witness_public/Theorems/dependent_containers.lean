import Distribution.examples.regression.trace.subterm_witness_public.BeyondSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.dependent_containers` of `examples/regression/trace/subterm-witness-public.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.dependent_containers.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.dependent_containers.deep :=
  SubtermWitnessPublic.dependent_containers.semantics_iff.2 SubtermWitnessPublic.dependent_containers_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.dependent_containers.holds via SubtermWitnessPublic.dependent_containers_proof
