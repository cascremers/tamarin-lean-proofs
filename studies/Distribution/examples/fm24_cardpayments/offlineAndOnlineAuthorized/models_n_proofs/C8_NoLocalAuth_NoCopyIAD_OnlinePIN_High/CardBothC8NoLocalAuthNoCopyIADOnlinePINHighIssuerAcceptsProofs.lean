import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.Shared.CardPINIssuerProofCommands

run_cmd CardPINIssuerProofCommands.check "C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High"

namespace C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High
open Tamarin.Semantics

theorem issuer_accepts_proof : issuer_accepts := by
  intro tr adm θ ht tx built i accept
  obtain ⟨ex,ok,rfl⟩ := adm.1
  exact Or.inl (fun ⟨j,decline⟩ => IssuerSafety.neverDeclines ok adm θ ht accept decline (IssuerSafety.pinOfflineSafe ok))

end C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High
