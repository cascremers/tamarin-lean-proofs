import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Csf26OTYT06AttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.alive_reader` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.alive_reader.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.alive_reader.deep :=
  OTYT06.Attack.alive_reader_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.alive_reader.fails via OTYT06.Attack.alive_reader_refutation
