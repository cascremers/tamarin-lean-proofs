import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_OnlinePIN_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardOnlineIssuerProofCommands

run_cmd CardOnlineIssuerProofCommands.check "C8_NoLocalAuth_NoCopyIAD_OnlinePIN_Low"

namespace C8_NoLocalAuth_NoCopyIAD_OnlinePIN_Low
open Tamarin.Semantics

theorem issuer_accepts_proof : issuer_accepts := by
  intro tr adm θ ht tx built i accept
  obtain ⟨ex,ok,rfl⟩ := adm.1
  exact Or.inl (fun ⟨j,decline⟩ => IssuerSafety.neverDeclines ok adm θ ht accept decline)

end C8_NoLocalAuth_NoCopyIAD_OnlinePIN_Low
