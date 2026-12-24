import Distribution.examples.features.xor.OTYT06_attacks_manual.Replay.recentalive_reader
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.recentalive_reader` of `examples/features/xor/OTYT06-attacks-manual.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.OTYT06_attacks_manual.recentalive_reader.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.recentalive_reader.deep :=
  OTYT06.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.OTYT06_attacks_manual.recentalive_reader.fails via OTYT06.Replay.refutation
