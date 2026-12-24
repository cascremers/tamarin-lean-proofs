import Distribution.examples.regression.trace.subterm_witness_public.BeyondSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.negative_constraint` of `examples/regression/trace/subterm-witness-public.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.negative_constraint.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.negative_constraint.deep :=
  SubtermWitnessPublic.negative_constraint.semantics_iff.2 SubtermWitnessPublic.negative_constraint_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.negative_constraint.holds via SubtermWitnessPublic.negative_constraint_proof
