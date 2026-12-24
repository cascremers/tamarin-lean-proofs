import Distribution.examples.csf26_ac.Shared.Csf26NSLPK3xorSessionSetupProofs
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.Csf26NSLPK3xorSessionSetupProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `NSLPK3XOR.session_key_setup_possible` of `examples/csf26-ac/fast/NSLPK3xor.spthy`, `examples/csf26-ac/jcs19-xor-UD/NSLPK3xor.spthy` holds in Tamarin's trace semantics. -/
theorem NSLPK3XOR.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3XOR.deep NSLPK3XOR.session_key_setup_possible.deep :=
  NSLPK3XOR.Replay.session_key_setup_possible_proof
#semantics_holds_axioms NSLPK3XOR.session_key_setup_possible.holds via NSLPK3XOR.Replay.session_key_setup_possible_proof
