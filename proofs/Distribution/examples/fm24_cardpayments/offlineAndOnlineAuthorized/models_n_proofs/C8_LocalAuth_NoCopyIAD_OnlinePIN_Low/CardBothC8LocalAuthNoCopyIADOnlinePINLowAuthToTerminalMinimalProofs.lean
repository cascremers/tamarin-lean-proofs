import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_Low.CardBothC8LocalAuthNoCopyIADOnlinePINLowAuthToTerminalProofs

namespace C8_LocalAuth_NoCopyIAD_OnlinePIN_Low

theorem auth_to_terminal_minimal_proof : auth_to_terminal_minimal := by
  intro tr adm θ ht term tb peer pb role rb t built u ⟨_,commit⟩
  rcases auth_to_terminal_proof tr adm θ ht term tb peer pb role rb t built u commit with good | leak
  · obtain ⟨⟨j,run,_⟩,_⟩ := good
    exact Or.inl ⟨j,run⟩
  · exact Or.inr leak

end C8_LocalAuth_NoCopyIAD_OnlinePIN_Low
