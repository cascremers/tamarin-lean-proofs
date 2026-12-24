import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Csf26OTYT06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.desynch_impossible` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.desynch_impossible.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.desynch_impossible.deep :=
  OTYT06.Attack.desynch_impossible_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.desynch_impossible.fails via OTYT06.Attack.desynch_impossible_refutation
