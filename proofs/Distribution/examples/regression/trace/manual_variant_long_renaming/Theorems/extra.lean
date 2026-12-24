import Distribution.examples.regression.trace.manual_variant_long_renaming.Replay.extra
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantLongRenaming.extra` of `examples/regression/trace/manual-variant-long-renaming.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_long_renaming.extra.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantLongRenaming.deep _root_.ManualVariantLongRenaming.extra.deep :=
  ManualVariantLongRenaming.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_long_renaming.extra.holds via ManualVariantLongRenaming.Replay.proof
