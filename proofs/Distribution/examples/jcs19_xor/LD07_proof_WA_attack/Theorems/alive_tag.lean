import Distribution.examples.jcs19_xor.LD07_proof_WA_attack.XorLD07WAAttackAliveProofs
import Distribution.examples.jcs19_xor.LD07_proof_WA_attack.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_WA_attack.alive_tag` of `examples/jcs19-xor/LD07_proof-WA-attack.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.alive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_WA_attack.deep _root_.LD07_WA_attack.alive_tag.deep :=
  LD07_WA_attack.alive_tag.semantics_iff.2 LD07_WA_attack.Alive.alive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.alive_tag.holds via LD07_WA_attack.Alive.alive_tag_proof
