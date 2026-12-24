import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.CardBothC8LocalAuthNoCopyIADOnlinePINHighAuthToTerminalProofs
import Distribution.examples.fm24_cardpayments.Shared.CardLocalIssuerProofCommands

set_option linter.unusedSimpArgs false in
run_cmd CardLocalIssuerProofCommands.check "C8_LocalAuth_NoCopyIAD_OnlinePIN_High"

namespace C8_LocalAuth_NoCopyIAD_OnlinePIN_High

theorem auth_to_issuer_proof : auth_to_issuer := by
  intro tr adm θ ht bank _ peer _ role _ t _ u commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  rcases LocalPayment.CardAuthentication.localIssuerCorrespondence ok adm θ ht commit with run | leak
  · exact Or.inl ⟨run,fun ⟨_,_,_,_,_,other,ne⟩ => ne (LocalPayment.CardAuthentication.commitTime ok adm θ ht other commit)⟩
  · exact Or.inr leak

end C8_LocalAuth_NoCopyIAD_OnlinePIN_High
