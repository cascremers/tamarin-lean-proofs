import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardIncompatibility
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.CardBothC8NoLocalAuthNoCopyIADNoCVMHighExecutableProofs

set_option tamarin.corpusLemmas true

namespace C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Replay
open Tamarin.Semantics GroundExecution

theorem offlineAuth_executable_refutation : ¬ offlineAuth_executable := by
  rintro ⟨tr, adm, claim⟩
  let b : GroundBindings theoryData.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨pan, _, tx, _, i, j, _, _, commit, _⟩ := claim θ b.sorted
  exact CardIncompatibility.noHigh (pan := pan) (transaction := tx) (T := theoryData)
    signatureOK (by decide) (by decide +kernel) (by decide +kernel)
    adm.1 (by decide +kernel) commit

end C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Replay
