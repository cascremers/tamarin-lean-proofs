import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.CardLocalRelayProofCommands

set_option linter.unusedSimpArgs false in
run_cmd CardLocalProofCommands.check "C8_LocalAuth_NoCopyIAD_OnlinePIN_High"

set_option linter.unusedSimpArgs false in
run_cmd CardLocalRelayProofCommands.check "C8_LocalAuth_NoCopyIAD_OnlinePIN_High"

namespace C8_LocalAuth_NoCopyIAD_OnlinePIN_High

theorem relay_resistance_proof : relay_resistance := by
  intro tr adm θ ht pan _ challenge _ response _ u check
  obtain ⟨ex,ok,rfl⟩ := adm.1
  exact LocalPayment.CardAuthentication.localRelayPhases ok adm θ ht check

end C8_LocalAuth_NoCopyIAD_OnlinePIN_High
