import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.CardBothC8LocalAuthNoCopyIADOnlinePINHighAuthToIssuerProofs

namespace C8_LocalAuth_NoCopyIAD_OnlinePIN_High

theorem auth_to_issuer_minimal_proof : auth_to_issuer_minimal := by
  intro tr adm θ ht bank bb peer pb role rb t built u ⟨_,commit⟩
  rcases auth_to_issuer_proof tr adm θ ht bank bb peer pb role rb t built u commit with good | leak
  · obtain ⟨⟨j,run,_⟩,_⟩ := good
    exact Or.inl ⟨j,run⟩
  · exact Or.inr leak

end C8_LocalAuth_NoCopyIAD_OnlinePIN_High
