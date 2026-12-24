import Distribution.examples.csf26_ac.Shared.Csf26NSLPK3xorAttackProofs
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.Csf26NSLPK3xorAttackProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `NSLPK3XOR.injective_agree` of `examples/csf26-ac/fast/NSLPK3xor.spthy`, `examples/csf26-ac/jcs19-xor-UD/NSLPK3xor.spthy` does not hold in Tamarin's trace semantics. -/
theorem NSLPK3XOR.injective_agree.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3XOR.deep NSLPK3XOR.injective_agree.deep :=
  NSLPK3XOR.Attack.injective_agree_refutation
#semantics_holds_axioms NSLPK3XOR.injective_agree.fails via NSLPK3XOR.Attack.injective_agree_refutation

/-- `NSLPK3XOR.nonce_secrecy` of `examples/csf26-ac/fast/NSLPK3xor.spthy`, `examples/csf26-ac/jcs19-xor-UD/NSLPK3xor.spthy` does not hold in Tamarin's trace semantics. -/
theorem NSLPK3XOR.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3XOR.deep NSLPK3XOR.nonce_secrecy.deep :=
  NSLPK3XOR.Attack.nonce_secrecy_refutation
#semantics_holds_axioms NSLPK3XOR.nonce_secrecy.fails via NSLPK3XOR.Attack.nonce_secrecy_refutation
