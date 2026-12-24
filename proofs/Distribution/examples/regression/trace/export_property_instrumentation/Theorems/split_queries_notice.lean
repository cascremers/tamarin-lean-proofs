import Distribution.examples.regression.trace.export_property_instrumentation.Proofs
import Distribution.examples.regression.trace.export_property_instrumentation.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `export_property_instrumentation.split_queries_notice` of `examples/regression/trace/export-property-instrumentation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.export_property_instrumentation.split_queries_notice.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.export_property_instrumentation.deep _root_.export_property_instrumentation.split_queries_notice.deep :=
  export_property_instrumentation.split_queries_notice.semantics_iff.2 export_property_instrumentation.split_queries_notice_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.export_property_instrumentation.split_queries_notice.holds via export_property_instrumentation.split_queries_notice_proof
