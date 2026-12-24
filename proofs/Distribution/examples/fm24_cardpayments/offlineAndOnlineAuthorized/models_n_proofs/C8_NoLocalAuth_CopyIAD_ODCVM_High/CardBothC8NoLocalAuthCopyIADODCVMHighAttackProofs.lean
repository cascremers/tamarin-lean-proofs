import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_ODCVM_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardAttack

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192

namespace C8_NoLocalAuth_CopyIAD_ODCVM_High.Replay
open DY Tamarin

#card_offline_attack CopyIAD ODCVM High

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s31 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem auth_to_terminal_refutation : ¬ auth_to_terminal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s31) (by native_decide)
    (((semantics_iff auth_to_terminal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s31 reachable linear restrictions_hold)

theorem auth_to_terminal_minimal_refutation : ¬ auth_to_terminal_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s31) (by native_decide)
    (((semantics_iff auth_to_terminal_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s31 reachable linear restrictions_hold)

theorem issuer_accepts_refutation : ¬ issuer_accepts := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s31) (by native_decide)
    (((semantics_iff issuer_accepts.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s31 reachable linear restrictions_hold)

theorem issuer_accepts_minimal_refutation : ¬ issuer_accepts_minimal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s31) (by native_decide)
    (((semantics_iff issuer_accepts_minimal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s31 reachable linear restrictions_hold)

theorem relay_resistance_refutation : ¬ relay_resistance := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s31) (by native_decide)
    (((semantics_iff relay_resistance.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s31 reachable linear restrictions_hold)

end C8_NoLocalAuth_CopyIAD_ODCVM_High.Replay
