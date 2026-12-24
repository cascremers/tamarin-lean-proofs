import Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.XorLAK06StateProofNiagreeTagProofs
import Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.XorLAK06StateProofNiagreeTagProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_proof_niagreeTag.helpingStackHash` of `examples/csf18-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy`, `examples/jcs19-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_niagreeTag.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_niagreeTag.deep LAK06_state_proof_niagreeTag.helpingStackHash.deep :=
  LAK06_state_proof_niagreeTag.helpingStackHash.semantics_iff.2 LAK06_state_proof_niagreeTag.helpingStackHash_proof
#semantics_holds_axioms LAK06_state_proof_niagreeTag.helpingStackHash.holds via LAK06_state_proof_niagreeTag.helpingStackHash_proof

/-- `LAK06_state_proof_niagreeTag.helpingUpdateKey` of `examples/csf18-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy`, `examples/jcs19-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_niagreeTag.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_niagreeTag.deep LAK06_state_proof_niagreeTag.helpingUpdateKey.deep :=
  LAK06_state_proof_niagreeTag.helpingUpdateKey.semantics_iff.2 LAK06_state_proof_niagreeTag.helpingUpdateKey_proof
#semantics_holds_axioms LAK06_state_proof_niagreeTag.helpingUpdateKey.holds via LAK06_state_proof_niagreeTag.helpingUpdateKey_proof
