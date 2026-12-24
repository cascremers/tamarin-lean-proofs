import Distribution.examples.regression.trace.manual_variant_export_name_collision.Replay.other
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantExportNameCollision.other` of `examples/regression/trace/manual-variant-export-name-collision.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.other.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantExportNameCollision.deep _root_.ManualVariantExportNameCollision.other.deep :=
  ManualVariantExportNameCollision.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.other.holds via ManualVariantExportNameCollision.Replay.proof
