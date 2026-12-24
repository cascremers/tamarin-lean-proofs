import Distribution.examples.jcs19_xor.LD07_proof_WA_attack.Jcs19LD07AgreementAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_WA_attack.recentalive_reader` of `examples/jcs19-xor/LD07_proof-WA-attack.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.recentalive_reader.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_WA_attack.deep _root_.LD07_WA_attack.recentalive_reader.deep :=
  LD07_WA_attack.Attack.recentalive_reader_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.recentalive_reader.fails via LD07_WA_attack.Attack.recentalive_reader_refutation
