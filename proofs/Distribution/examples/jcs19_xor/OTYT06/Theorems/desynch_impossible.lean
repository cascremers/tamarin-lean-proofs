import Distribution.examples.jcs19_xor.OTYT06.Jcs19OTYT06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.desynch_impossible` of `examples/jcs19-xor/OTYT06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.desynch_impossible.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.desynch_impossible.deep :=
  OTYT06.Replay.desynch_impossible_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.desynch_impossible.fails via OTYT06.Replay.desynch_impossible_refutation
