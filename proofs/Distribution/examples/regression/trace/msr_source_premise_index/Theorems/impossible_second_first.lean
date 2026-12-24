import Distribution.examples.regression.trace.msr_source_premise_index.Proofs
import Distribution.examples.regression.trace.msr_source_premise_index.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SourcePremiseIndex.impossible_second_first` of `examples/regression/trace/msr-source-premise-index.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.impossible_second_first.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SourcePremiseIndex.deep _root_.SourcePremiseIndex.impossible_second_first.deep :=
  SourcePremiseIndex.impossible_second_first.semantics_iff.2 SourcePremiseIndex.impossible_second_first_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.impossible_second_first.holds via SourcePremiseIndex.impossible_second_first_proof
