import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.PrintedSecrecyStateLAK06TagAgreementProofs
import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.PrintedSecrecyStateLAK06TagAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state_proof_secrecy.noninjectiveagreementTAG` of `examples/csf18-xor/LAK06_state_proof-secrecy.spthy`, `examples/jcs19-xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state_proof_secrecy.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state_proof_secrecy.deep LAK06_state_proof_secrecy.noninjectiveagreementTAG.deep :=
  LAK06_state_proof_secrecy.noninjectiveagreementTAG.semantics_iff.2 LAK06_state_proof_secrecy.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms LAK06_state_proof_secrecy.noninjectiveagreementTAG.holds via LAK06_state_proof_secrecy.TagAgreement.noninjectiveagreementTAG_proof
