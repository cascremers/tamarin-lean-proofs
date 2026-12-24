import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_ODCVM_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardAttack

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192

namespace C8_NoLocalAuth_NoCopyIAD_ODCVM_High.Replay
open DY Tamarin

#tamarin_model_correspondence

namespace Offline

#card_offline_attack NoCopyIAD ODCVM High

theorem restrictions_hold : theoryData.restrictionsHold s31 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

end Offline

namespace Online

#card_online_attack ODCVM High both

theorem restrictions_hold : theoryData.restrictionsHold s36 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

end Online

theorem auth_to_issuer_minimal_refutation : ¬ auth_to_issuer_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff Online.s36) (by native_decide)
    (((semantics_iff auth_to_issuer_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      Online.s36 Online.reachable Online.linear Online.restrictions_hold)

theorem auth_to_terminal_minimal_refutation : ¬ auth_to_terminal_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff Offline.s31) (by native_decide)
    (((semantics_iff auth_to_terminal_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      Offline.s31 Offline.reachable Offline.linear Offline.restrictions_hold)

theorem issuer_accepts_refutation : ¬ issuer_accepts := fun h =>
  TamarinDyLean.ev_false (actionAt_iff Offline.s31) (by native_decide)
    (((semantics_iff issuer_accepts.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      Offline.s31 Offline.reachable Offline.linear Offline.restrictions_hold)

theorem issuer_accepts_minimal_refutation : ¬ issuer_accepts_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff Offline.s31) (by native_decide)
    (((semantics_iff issuer_accepts_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      Offline.s31 Offline.reachable Offline.linear Offline.restrictions_hold)

theorem relay_resistance_refutation : ¬ relay_resistance := fun h =>
  TamarinDyLean.ev_false (actionAt_iff Offline.s31) (by native_decide)
    (((semantics_iff relay_resistance.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      Offline.s31 Offline.reachable Offline.linear Offline.restrictions_hold)

end C8_NoLocalAuth_NoCopyIAD_ODCVM_High.Replay
