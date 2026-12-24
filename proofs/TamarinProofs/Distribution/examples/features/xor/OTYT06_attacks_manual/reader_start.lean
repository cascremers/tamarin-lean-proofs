import Distribution.examples.features.xor.OTYT06_attacks_manual.XorOTYT06AttacksManualProofs
import Generated.Correspondence.Distribution.examples.features.xor.OTYT06_attacks_manual.Theory
import TamarinDyLean.SemanticsHolds

/-- `OTYT06.reader_start` of `examples/features/xor/OTYT06-attacks-manual.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.OTYT06_attacks_manual.reader_start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.reader_start.deep :=
  OTYT06.reader_start.semantics_iff.2 OTYT06.reader_start_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.OTYT06_attacks_manual.reader_start.holds via OTYT06.reader_start_proof
