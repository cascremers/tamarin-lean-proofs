import Distribution.examples.regression.trace.subterm_witness_public.BeyondSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.guard_shape` of `examples/regression/trace/subterm-witness-public.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.guard_shape.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.guard_shape.deep :=
  fun h => SubtermWitnessPublic.guard_shape_proof (SubtermWitnessPublic.guard_shape.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.guard_shape.fails via SubtermWitnessPublic.guard_shape_proof
