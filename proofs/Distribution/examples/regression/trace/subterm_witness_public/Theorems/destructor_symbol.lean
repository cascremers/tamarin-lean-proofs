import Distribution.examples.regression.trace.subterm_witness_public.BeyondSubtermWitnessPublicProofs
import Distribution.examples.regression.trace.subterm_witness_public.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SubtermWitnessPublic.destructor_symbol` of `examples/regression/trace/subterm-witness-public.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.destructor_symbol.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SubtermWitnessPublic.deep _root_.SubtermWitnessPublic.destructor_symbol.deep :=
  fun h => SubtermWitnessPublic.destructor_symbol_proof (SubtermWitnessPublic.destructor_symbol.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.subterm_witness_public.destructor_symbol.fails via SubtermWitnessPublic.destructor_symbol_proof
