import Distribution.examples.regression.trace.export_property_instrumentation.Proofs
import Distribution.examples.regression.trace.export_property_instrumentation.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `export_property_instrumentation.completion_required` of `examples/regression/trace/export-property-instrumentation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.export_property_instrumentation.completion_required.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.export_property_instrumentation.deep _root_.export_property_instrumentation.completion_required.deep :=
  export_property_instrumentation.completion_required.semantics_iff.2 export_property_instrumentation.completion_required_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.export_property_instrumentation.completion_required.holds via export_property_instrumentation.completion_required_proof
