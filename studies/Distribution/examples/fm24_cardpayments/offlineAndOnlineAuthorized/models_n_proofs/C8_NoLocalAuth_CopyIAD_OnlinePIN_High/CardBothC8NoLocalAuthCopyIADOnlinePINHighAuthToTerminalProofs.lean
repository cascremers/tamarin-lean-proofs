import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High.CardBothC8NoLocalAuthCopyIADOnlinePINHighAuthToIssuerProofs
import Distribution.examples.fm24_cardpayments.Shared.CardTerminalProofCommands

set_option linter.unusedSimpArgs false in
run_cmd CardTerminalProofCommands.check "C8_NoLocalAuth_CopyIAD_OnlinePIN_High"

namespace C8_NoLocalAuth_CopyIAD_OnlinePIN_High
open Tamarin.Semantics

theorem auth_to_terminal_proof : auth_to_terminal := by
  intro tr adm θ ht bank _ peer _ role _ t _ u commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  rcases CardReplay.CardAuthentication.terminalCorrespondence ok adm θ ht (by decide +kernel) commit with run | leaked
  · exact Or.inl ⟨run,fun ⟨b,_,p,_,v,other,ne⟩ => ne (CardReplay.CardAuthentication.terminalTime ok adm θ ht (by decide +kernel) other commit)⟩
  · exact Or.inr leaked

end C8_NoLocalAuth_CopyIAD_OnlinePIN_High
