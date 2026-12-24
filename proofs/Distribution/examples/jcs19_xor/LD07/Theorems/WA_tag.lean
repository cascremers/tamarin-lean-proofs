import Distribution.examples.jcs19_xor.LD07.Jcs19LD07AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.WA_tag` of `examples/jcs19-xor/LD07.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07.WA_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.WA_tag.deep :=
  LD07.Attack.WA_tag_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07.WA_tag.fails via LD07.Attack.WA_tag_refutation
