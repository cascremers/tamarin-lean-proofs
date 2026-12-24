import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.Csf26LD07AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.recentalive_reader` of `examples/csf26-ac/jcs19-xor-UD/LD07.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.recentalive_reader.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.recentalive_reader.deep :=
  LD07.Attack.recentalive_reader_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.recentalive_reader.fails via LD07.Attack.recentalive_reader_refutation
