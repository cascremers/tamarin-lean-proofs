import Distribution.examples.regression.trace.subterm_witness_public.MiscSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.destructor_containing_message` of `examples/regression/trace/subterm-witness-public.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.destructor_containing_message.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.destructor_containing_message.deep :=
  fun h => SubtermWitnessPublic.destructor_containing_message_proof (SubtermWitnessPublic.destructor_containing_message.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.destructor_containing_message.fails via SubtermWitnessPublic.destructor_containing_message_proof
