import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High.CardBothC8NoLocalAuthCopyIADOnlinePINHighAuthToIssuerProofs

namespace C8_NoLocalAuth_CopyIAD_OnlinePIN_High
open Tamarin.Semantics

theorem auth_to_issuer_minimal_proof : auth_to_issuer_minimal := by
  intro tr adm θ ht bank hb peer hp role hr t htx u premise
  rcases auth_to_issuer_proof tr adm θ ht bank hb peer hp role hr t htx u premise.2 with ⟨⟨j,run,_⟩,_⟩ | leaked
  · exact Or.inl ⟨j,run⟩
  · exact Or.inr leaked

end C8_NoLocalAuth_CopyIAD_OnlinePIN_High
