import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Csf26OTYT06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.WA_tag` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.WA_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.WA_tag.deep :=
  OTYT06.Attack.WA_tag_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.WA_tag.fails via OTYT06.Attack.WA_tag_refutation
