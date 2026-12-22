import TamarinSemanticsHolds.TamarinReplay.examples.regression.trace.manual_variant_singleton.false_safety

theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantSingleton.deep _root_.ManualVariantSingleton.false_safety.deep :=
  _root_.ManualVariantSingleton.false_safety.fails
