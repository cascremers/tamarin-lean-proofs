import Distribution.examples.features.xor.OTYT06.FeatureOTYT06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.recentalive_reader` of `examples/features/xor/OTYT06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.OTYT06.recentalive_reader.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.recentalive_reader.deep :=
  OTYT06.Replay.recentalive_reader_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.OTYT06.recentalive_reader.fails via OTYT06.Replay.recentalive_reader_refutation
