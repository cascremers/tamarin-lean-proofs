import Distribution.examples.regression.trace.manual_variant_export_name_collision.Replay.normal
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantExportNameCollision.normal` of `examples/regression/trace/manual-variant-export-name-collision.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.normal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantExportNameCollision.deep _root_.ManualVariantExportNameCollision.normal.deep :=
  ManualVariantExportNameCollision.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.normal.holds via ManualVariantExportNameCollision.Replay.proof
