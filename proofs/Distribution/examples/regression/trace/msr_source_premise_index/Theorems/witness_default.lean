import Distribution.examples.regression.trace.msr_source_premise_index.Replay.witness_default
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SourcePremiseIndex.witness_default` of `examples/regression/trace/msr-source-premise-index.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.witness_default.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SourcePremiseIndex.deep _root_.SourcePremiseIndex.witness_default.deep :=
  SourcePremiseIndex.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.witness_default.holds via SourcePremiseIndex.Replay.proof
