import Distribution.examples.regression.trace.manual_variant_export_name_collision.Replay.other_normal
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantExportNameCollision.other_normal` of `examples/regression/trace/manual-variant-export-name-collision.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.other_normal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantExportNameCollision.deep _root_.ManualVariantExportNameCollision.other_normal.deep :=
  ManualVariantExportNameCollision.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.other_normal.holds via ManualVariantExportNameCollision.Replay.proof
