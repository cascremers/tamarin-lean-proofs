import Distribution.examples.regression.trace.subterm_witness_public.BeyondSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.disequality` of `examples/regression/trace/subterm-witness-public.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.disequality.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.disequality.deep :=
  SubtermWitnessPublic.disequality.semantics_iff.2 SubtermWitnessPublic.disequality_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.disequality.holds via SubtermWitnessPublic.disequality_proof
