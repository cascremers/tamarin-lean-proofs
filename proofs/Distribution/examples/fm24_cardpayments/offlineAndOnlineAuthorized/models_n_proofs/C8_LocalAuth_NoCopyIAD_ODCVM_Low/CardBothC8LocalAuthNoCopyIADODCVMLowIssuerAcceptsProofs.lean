import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_ODCVM_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.CardLocalProofCommands

set_option linter.unusedSimpArgs false in
run_cmd CardLocalProofCommands.check "C8_LocalAuth_NoCopyIAD_ODCVM_Low"

namespace C8_LocalAuth_NoCopyIAD_ODCVM_Low

theorem issuer_accepts_proof : issuer_accepts := by
  intro tr adm θ ht t _ u accepted
  obtain ⟨ex,ok,rfl⟩ := adm.1
  exact LocalPayment.CardAuthentication.localAcceptance ok adm θ ht accepted

end C8_LocalAuth_NoCopyIAD_ODCVM_Low
