import Distribution.examples.regression.trace.subterm_witness_public.MiscSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.independent_containers` of `examples/regression/trace/subterm-witness-public.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.independent_containers.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.independent_containers.deep :=
  SubtermWitnessPublic.independent_containers.semantics_iff.2 SubtermWitnessPublic.independent_containers_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.independent_containers.holds via SubtermWitnessPublic.independent_containers_proof
