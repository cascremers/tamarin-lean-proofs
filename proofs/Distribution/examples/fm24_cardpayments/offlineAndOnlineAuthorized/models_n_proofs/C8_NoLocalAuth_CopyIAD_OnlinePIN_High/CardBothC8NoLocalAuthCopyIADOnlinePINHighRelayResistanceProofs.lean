import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High.CardBothC8NoLocalAuthCopyIADOnlinePINHighAuthToTerminalProofs
import Distribution.examples.fm24_cardpayments.Shared.CardRelayProofCommands

set_option linter.unusedSimpArgs false in
run_cmd CardRelayProofCommands.check "C8_NoLocalAuth_CopyIAD_OnlinePIN_High"

namespace C8_NoLocalAuth_CopyIAD_OnlinePIN_High
open Tamarin.Semantics

theorem relay_resistance_proof : relay_resistance := by
  intro tr adm θ ht pan _ challenge _ response _ u check
  obtain ⟨ex,ok,rfl⟩ := adm.1
  exact CardReplay.CardAuthentication.relayPhases ok adm θ ht (by decide +kernel) check

end C8_NoLocalAuth_CopyIAD_OnlinePIN_High
