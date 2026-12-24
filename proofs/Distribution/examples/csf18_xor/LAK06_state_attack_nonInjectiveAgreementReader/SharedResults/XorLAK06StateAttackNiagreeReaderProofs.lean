import Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.XorLAK06StateAttackNiagreeReaderProofs
import Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.XorLAK06StateAttackNiagreeReaderProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_attack_niagree_Reader.helpingStackHash` of `examples/csf18-xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy`, `examples/jcs19-xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_attack_niagree_Reader.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_attack_niagree_Reader.deep LAK06_state_attack_niagree_Reader.helpingStackHash.deep :=
  LAK06_state_attack_niagree_Reader.helpingStackHash.semantics_iff.2 LAK06_state_attack_niagree_Reader.helpingStackHash_proof
#semantics_holds_axioms LAK06_state_attack_niagree_Reader.helpingStackHash.holds via LAK06_state_attack_niagree_Reader.helpingStackHash_proof

/-- `LAK06_state_attack_niagree_Reader.helpingUpdateKey` of `examples/csf18-xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy`, `examples/jcs19-xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_attack_niagree_Reader.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_attack_niagree_Reader.deep LAK06_state_attack_niagree_Reader.helpingUpdateKey.deep :=
  LAK06_state_attack_niagree_Reader.helpingUpdateKey.semantics_iff.2 LAK06_state_attack_niagree_Reader.helpingUpdateKey_proof
#semantics_holds_axioms LAK06_state_attack_niagree_Reader.helpingUpdateKey.holds via LAK06_state_attack_niagree_Reader.helpingUpdateKey_proof
