import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.CardBothC8LocalAuthNoCopyIADOnlinePINHighRelayResistanceProofs
import Distribution.examples.fm24_cardpayments.Shared.CardLocalAgreementProofCommands

set_option linter.unusedSimpArgs false in
run_cmd CardLocalAgreementProofCommands.check "C8_LocalAuth_NoCopyIAD_OnlinePIN_High"

namespace C8_LocalAuth_NoCopyIAD_OnlinePIN_High

theorem auth_to_terminal_proof : auth_to_terminal := by
  intro tr adm θ ht term _ peer _ role _ t _ u commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  rcases LocalPayment.CardAuthentication.localTerminalCorrespondence ok adm θ ht commit with run | leak
  · exact Or.inl ⟨run,fun ⟨_,_,_,_,_,other,ne⟩ => ne (LocalPayment.CardAuthentication.localCommitTime ok other commit)⟩
  · exact Or.inr leak

end C8_LocalAuth_NoCopyIAD_OnlinePIN_High
