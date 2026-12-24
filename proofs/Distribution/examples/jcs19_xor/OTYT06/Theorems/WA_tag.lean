import Distribution.examples.jcs19_xor.OTYT06.Jcs19OTYT06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.WA_tag` of `examples/jcs19-xor/OTYT06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.WA_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.WA_tag.deep :=
  OTYT06.Replay.WA_tag_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.WA_tag.fails via OTYT06.Replay.WA_tag_refutation
