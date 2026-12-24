import Distribution.examples.regression.trace.subterm_witness_public.MiscSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.shared_container` of `examples/regression/trace/subterm-witness-public.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.shared_container.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.shared_container.deep :=
  SubtermWitnessPublic.shared_container.semantics_iff.2 SubtermWitnessPublic.shared_container_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.shared_container.holds via SubtermWitnessPublic.shared_container_proof
