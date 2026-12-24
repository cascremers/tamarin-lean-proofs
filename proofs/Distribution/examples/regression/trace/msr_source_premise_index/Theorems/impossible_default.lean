import Distribution.examples.regression.trace.msr_source_premise_index.Proofs
import Distribution.examples.regression.trace.msr_source_premise_index.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SourcePremiseIndex.impossible_default` of `examples/regression/trace/msr-source-premise-index.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.impossible_default.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SourcePremiseIndex.deep _root_.SourcePremiseIndex.impossible_default.deep :=
  SourcePremiseIndex.impossible_default.semantics_iff.2 SourcePremiseIndex.impossible_default_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_source_premise_index.impossible_default.holds via SourcePremiseIndex.impossible_default_proof
