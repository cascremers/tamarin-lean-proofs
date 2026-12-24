import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.Shared.HandoverXnPlan

set_option tamarin.corpusLemmas true

#tamarin_dylean «5G_xn_handover».deep as «5G_xn_handover».Replay
namespace «5G_xn_handover».Replay
open DY Tamarin

def itinerary : Array HandoverSteps.Step := #[
  HandoverXnPlan.init_CN (.fresh 0) [],
  HandoverXnPlan.init_RAN (.fresh 4) [],
  HandoverXnPlan.init_RAN (.fresh 8) [],
  HandoverXnPlan.create_UE (.fresh 0) (.fresh 12) [2],
  HandoverXnPlan.init_UE (.fresh 4) (.fresh 12) (.fresh 0) (.fresh 15) (.fresh 16) (.fresh 17) (.fresh 18)
    [14, 2, 6],
  HandoverXnPlan.connect_networks_Xn (.fresh 4) (.fresh 8) [6, 10],
  HandoverXnPlan.connect_networks_N2_N3 (.fresh 4) (.fresh 0) (.fresh 31) (.fresh 32) [6, 2],
  HandoverXnPlan.connect_networks_N2_N3 (.fresh 8) (.fresh 0) (.fresh 36) (.fresh 37) [10, 2],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.sran_snd_ho_req_hkd (.fresh 4) (.fresh 8) HandoverXnPlan.m1 (.fresh 16) (.pub "0")
    (.pub "0") (.fresh 18) (.fresh 43) [25, 29, 42],
  HandoverXnPlan.send_secure (.fresh 43) (.fresh 4) (.fresh 8) HandoverXnPlan.m7 [46],
  HandoverXnPlan.receive_secure (.fresh 43) (.fresh 4) (.fresh 8) HandoverXnPlan.m7 [48],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.tran_rcv_ho_req_snd_ack (.fresh 4) (.fresh 8) (.fresh 18) (.fresh 0) (.fresh 12) (.fresh 43)
    HandoverXnPlan.m2 (.pub "0") (.fresh 16) (.fresh 53) [24, 29, 50, 52],
  HandoverXnPlan.send_secure (.fresh 43) (.fresh 8) (.fresh 4) HandoverXnPlan.m10 [57],
  HandoverXnPlan.receive_secure (.fresh 43) (.fresh 8) (.fresh 4) HandoverXnPlan.m10 [59],
  HandoverXnPlan.sran_rcv_ho_req_ack (.fresh 4) (.fresh 8) HandoverXnPlan.m1 HandoverXnPlan.m2 (.fresh 16)
    (.pub "0") (.fresh 43) (.fresh 53) [45, 61],
  HandoverXnPlan.sran_snd_ran_init_and_sn_status_transfer (.fresh 4) (.fresh 8) HandoverXnPlan.m1
    HandoverXnPlan.m2 (.fresh 53) (.pub "0") (.fresh 43) [63],
  HandoverXnPlan.send_secure (.fresh 43) (.fresh 4) (.fresh 8) (.pub "sn_status_transfer") [66],
  HandoverXnPlan.receive_secure (.fresh 43) (.fresh 4) (.fresh 8) (.pub "sn_status_transfer") [69],
  .input HandoverXnPlan.m14 (.sent 67),
  HandoverXnPlan.ue_rcv_ran_init_hkd (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15) (.fresh 15)
    HandoverXnPlan.m0 HandoverXnPlan.m1 HandoverXnPlan.m1 (.pub "0") (.fresh 0) (.fresh 53) [26, 14, 73],
  HandoverXnPlan.ue_snd_ran_completion (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15) (.fresh 15)
    HandoverXnPlan.m0 HandoverXnPlan.m2 HandoverXnPlan.m1 (.pub "0") [75],
  .input HandoverXnPlan.m15 (.sent 79),
  HandoverXnPlan.tran_rcv_sn_status_transfer_and_ran_completion (.fresh 4) (.fresh 8) HandoverXnPlan.m2
    (.fresh 53) (.fresh 18) (.pub "0") (.fresh 43) (.fresh 0) (.fresh 12) [55, 56, 71, 81],
  HandoverXnPlan.tran_snd_n2_path_switch_req (.fresh 4) (.fresh 8) HandoverXnPlan.m2 (.fresh 53) (.fresh 18)
    (.pub "0") (.fresh 43) (.fresh 36) (.fresh 0) [83, 39],
  HandoverXnPlan.send_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m16 [87],
  HandoverXnPlan.receive_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m16 [89],
  HandoverXnPlan.cn_rcv_n2_path_switch_req_snd_n3_end_marker (.fresh 4) (.fresh 8) (.fresh 0) (.fresh 15)
    HandoverXnPlan.m0 (.fresh 18) HandoverXnPlan.m17 (.pub "0") (.fresh 12) (.fresh 36) (.fresh 32)
    [27, 84, 39, 35, 91],
  HandoverXnPlan.send_secure (.fresh 32) (.fresh 0) (.fresh 4) (.pub "n3_end_marker") [94],
  HandoverXnPlan.receive_secure (.fresh 32) (.fresh 0) (.fresh 4) (.pub "n3_end_marker") [97],
  HandoverXnPlan.sran_fwd_n3_end_marker (.fresh 4) (.fresh 8) HandoverXnPlan.m1 HandoverXnPlan.m2 (.fresh 43)
    (.fresh 32) (.fresh 0) [65, 35, 99],
  HandoverXnPlan.send_secure (.fresh 43) (.fresh 4) (.fresh 8) (.pub "n3_end_marker") [102],
  HandoverXnPlan.receive_secure (.fresh 43) (.fresh 4) (.fresh 8) (.pub "n3_end_marker") [104],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.cn_snd_n2_path_switch_req_ack (.fresh 4) (.fresh 8) (.fresh 0) (.fresh 15) HandoverXnPlan.m0
    (.fresh 18) HandoverXnPlan.m17 (.pub "0") (.fresh 36) (.fresh 12) (.fresh 109) [93, 39, 95, 23, 108],
  HandoverXnPlan.send_secure (.fresh 36) (.fresh 0) (.fresh 8) HandoverXnPlan.m21 [114],
  HandoverXnPlan.receive_secure (.fresh 36) (.fresh 0) (.fresh 8) HandoverXnPlan.m21 [116],
  HandoverXnPlan.tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources (.fresh 4) (.fresh 8)
    HandoverXnPlan.m2 (.fresh 53) (.pub "0") (.fresh 43) (.fresh 36) (.fresh 0) HandoverXnPlan.m18
    HandoverXnPlan.m19 [86, 39, 106, 118],
  HandoverXnPlan.send_secure (.fresh 43) (.fresh 8) (.fresh 4) (.pub "release_resources") [121],
  HandoverXnPlan.receive_secure (.fresh 43) (.fresh 8) (.fresh 4) (.pub "release_resources") [123],
  HandoverXnPlan.sran_receve_release_resources (.fresh 4) (.fresh 8) HandoverXnPlan.m1 HandoverXnPlan.m2
    (.fresh 43) [101, 125],
  HandoverXnPlan.ue_snd_registration_req (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15)
    (.fresh 15) HandoverXnPlan.m0 HandoverXnPlan.m2 HandoverXnPlan.m1 (.pub "0") [78],
  .input HandoverXnPlan.m23 (.sent 129),
  HandoverXnPlan.tran_fwd_registration_req (.fresh 4) (.fresh 8) HandoverXnPlan.m2 (.fresh 53)
    HandoverXnPlan.m18 HandoverXnPlan.m19 (.fresh 43) (.fresh 36) (.fresh 0) (.fresh 17) [120, 39, 131],
  HandoverXnPlan.send_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m22 [134],
  HandoverXnPlan.receive_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m22 [136],
  HandoverXnPlan.cn_rcv_registration_req_registration_accept (.fresh 8) (.fresh 0) (.fresh 15)
    HandoverXnPlan.m0 (.fresh 109) HandoverXnPlan.m18 HandoverXnPlan.m19 (.fresh 36) (.fresh 17)
    [111, 39, 138],
  .input HandoverXnPlan.m24 (.sent 141),
  HandoverXnPlan.ue_rcv_registration_accept (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15)
    (.fresh 15) HandoverXnPlan.m0 HandoverXnPlan.m2 HandoverXnPlan.m1 (.pub "0") (.fresh 0) [128, 14, 143]
]

run_cmd HandoverSteps.replay itinerary

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s50 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_hkd_proof : executability_hkd := by
  apply (semantics_iff executability_hkd.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s50, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s50) (by native_decide)⟩

end «5G_xn_handover».Replay
