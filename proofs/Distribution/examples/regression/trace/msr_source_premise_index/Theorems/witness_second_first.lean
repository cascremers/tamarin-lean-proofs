import Distribution.examples.regression.trace.msr_source_premise_index.Replay.witness_second_first
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SourcePremiseIndex.witness_second_first` of `examples/regression/trace/msr-source-premise-index.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.witness_second_first.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SourcePremiseIndex.deep _root_.SourcePremiseIndex.witness_second_first.deep :=
  SourcePremiseIndex.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.witness_second_first.holds via SourcePremiseIndex.Replay.proof
