import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardAttack

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192

namespace C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.Replay
open DY Tamarin

#card_online_attack OnlinePIN High both

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s36 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem auth_to_issuer_minimal_refutation : ¬ auth_to_issuer_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s36) (by native_decide)
    (((semantics_iff auth_to_issuer_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s36 reachable linear restrictions_hold)

theorem auth_to_terminal_minimal_refutation : ¬ auth_to_terminal_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s36) (by native_decide)
    (((semantics_iff auth_to_terminal_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s36 reachable linear restrictions_hold)

theorem relay_resistance_refutation : ¬ relay_resistance := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s36) (by native_decide)
    (((semantics_iff relay_resistance.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s36 reachable linear restrictions_hold)

end C8_NoLocalAuth_NoCopyIAD_OnlinePIN_High.Replay
