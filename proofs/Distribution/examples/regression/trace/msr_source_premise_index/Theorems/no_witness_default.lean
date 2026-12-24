import Distribution.examples.regression.trace.msr_source_premise_index.Proofs
import Distribution.examples.regression.trace.msr_source_premise_index.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SourcePremiseIndex.no_witness_default` of `examples/regression/trace/msr-source-premise-index.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.no_witness_default.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SourcePremiseIndex.deep _root_.SourcePremiseIndex.no_witness_default.deep :=
  fun h => SourcePremiseIndex.no_witness_default_proof (SourcePremiseIndex.no_witness_default.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.no_witness_default.fails via SourcePremiseIndex.no_witness_default_proof
