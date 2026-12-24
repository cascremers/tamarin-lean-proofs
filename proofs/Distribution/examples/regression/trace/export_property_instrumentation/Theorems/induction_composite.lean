import Distribution.examples.regression.trace.export_property_instrumentation.Proofs
import Distribution.examples.regression.trace.export_property_instrumentation.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `export_property_instrumentation.induction_composite` of `examples/regression/trace/export-property-instrumentation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.export_property_instrumentation.induction_composite.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.export_property_instrumentation.deep _root_.export_property_instrumentation.induction_composite.deep :=
  export_property_instrumentation.induction_composite.semantics_iff.2 export_property_instrumentation.induction_composite_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.export_property_instrumentation.induction_composite.holds via export_property_instrumentation.induction_composite_proof
