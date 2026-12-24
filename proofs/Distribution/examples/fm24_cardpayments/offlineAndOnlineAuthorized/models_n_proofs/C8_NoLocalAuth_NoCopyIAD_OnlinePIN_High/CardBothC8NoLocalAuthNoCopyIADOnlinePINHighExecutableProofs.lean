import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardTransaction

set_option tamarin.corpusLemmas true

namespace C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.Replay
open DY Tamarin

#card_trace NoLocalAuth NoCopyIAD OnlinePIN High both

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s36 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executable_proof : executable := by
  apply (semantics_iff executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s36, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s36) (by native_decide)⟩

end C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.Replay
