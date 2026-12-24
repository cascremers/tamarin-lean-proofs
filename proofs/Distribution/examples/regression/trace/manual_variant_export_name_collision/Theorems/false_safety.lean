import Distribution.examples.regression.trace.manual_variant_export_name_collision.Replay.false_safety
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantExportNameCollision.false_safety` of `examples/regression/trace/manual-variant-export-name-collision.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantExportNameCollision.deep _root_.ManualVariantExportNameCollision.false_safety.deep :=
  ManualVariantExportNameCollision.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_export_name_collision.false_safety.fails via ManualVariantExportNameCollision.Replay.refutation
