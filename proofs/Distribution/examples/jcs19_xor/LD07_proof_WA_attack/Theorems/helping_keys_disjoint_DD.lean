import Distribution.examples.jcs19_xor.LD07_proof_WA_attack.BeyondXorLD07WAAttackProofs
import Distribution.examples.jcs19_xor.LD07_proof_WA_attack.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_WA_attack.helping_keys_disjoint_DD` of `examples/jcs19-xor/LD07_proof-WA-attack.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.helping_keys_disjoint_DD.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_WA_attack.deep _root_.LD07_WA_attack.helping_keys_disjoint_DD.deep :=
  LD07_WA_attack.helping_keys_disjoint_DD.semantics_iff.2 LD07_WA_attack.helping_keys_disjoint_DD_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.helping_keys_disjoint_DD.holds via LD07_WA_attack.helping_keys_disjoint_DD_proof
