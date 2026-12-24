import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Plan

set_option tamarin.corpusLemmas true

#tamarin_dylean «5G_n2_handover».deep as «5G_n2_handover».Replay
namespace «5G_n2_handover».Replay
open DY Tamarin

def itinerary : Array HandoverSteps.Step := #[
  HandoverN2Plan.init_CN (.fresh 0) [],
  HandoverN2Plan.init_HN (.fresh 4) (.fresh 5) [],
  HandoverN2Plan.init_RAN (.fresh 10) [],
  HandoverN2Plan.init_RAN (.fresh 14) [],
  HandoverN2Plan.create_UE (.fresh 0) (.fresh 18) (.fresh 19) [2],
  HandoverN2Plan.init_UE (.fresh 10) (.fresh 14) (.fresh 18) (.fresh 19) (.fresh 0) (.fresh 5) (.fresh 4)
    (.fresh 22) (.fresh 23) (.fresh 24) [21, 2, 7, 12, 16],
  HandoverN2Plan.connect_networks_N2 (.fresh 10) (.fresh 0) (.fresh 34) [12, 2],
  HandoverN2Plan.connect_networks_N2 (.fresh 14) (.fresh 0) (.fresh 37) [16, 2],
  HandoverN2Plan.sran_snd_ho_req (.fresh 10) (.fresh 14) HandoverN2Plan.m1 (.fresh 24) (.fresh 34) (.fresh 0)
    [31, 36],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m5 [42],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m5 [44],
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.cn_fwd_ho_req_hkd_new_kamf (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m0
    (.fresh 24) HandoverN2Plan.m6 (.pub "0") (.fresh 5) (.fresh 18) (.fresh 19) (.fresh 34) (.fresh 37)
    (.fresh 49) [33, 21, 36, 39, 30, 46, 48],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m13 [58],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m13 [60],
  .input (.pub "1") (.pub "1"),
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.tran_rcv_ho_req_snd_ack (.fresh 10) (.fresh 14) (.fresh 24) (.fresh 0) (.fresh 18)
    (.fresh 37) HandoverN2Plan.m8 (.pub "0") (.pub "1") HandoverN2Plan.m2 [56, 39, 62, 64, 66],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m18 [70],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m18 [72],
  HandoverN2Plan.cn_rcv_ho_req_ack (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m7
    HandoverN2Plan.m19 HandoverN2Plan.m9 (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0") (.fresh 5)
    (.fresh 37) HandoverN2Plan.m14 [51, 39, 74],
  .input (.pub "1") (.pub "1"),
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.cn_snd_ho_cmd (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m7
    HandoverN2Plan.m19 (.pub "1") (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0") (.fresh 5)
    (.fresh 18) (.fresh 34) [76, 69, 36, 78, 80],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m21 [84],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m21 [86],
  .input (.pub "1") (.pub "1"),
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.sran_fwd_ho_cmd_snd_uplink_ran_status_transfer (.fresh 10) (.fresh 14) HandoverN2Plan.m1
    (.fresh 24) (.fresh 34) (.fresh 0) (.pub "0") (.pub "1") HandoverN2Plan.m14 [41, 36, 88, 90, 92],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "uplink_ran_status_transfer") [95],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "uplink_ran_status_transfer") [98],
  .input HandoverN2Plan.m25 (.sent 96),
  HandoverN2Plan.ue_rcv_ho_cmd_new_kamf (.fresh 10) (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22)
    (.fresh 22) HandoverN2Plan.m0 HandoverN2Plan.m1 HandoverN2Plan.m1 (.pub "0") (.fresh 0) (.fresh 5)
    (.fresh 19) [32, 21, 102],
  HandoverN2Plan.cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer (.fresh 10) (.fresh 14)
    (.fresh 0) (.fresh 22) HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 24) (.fresh 49) HandoverN2Plan.m20
    (.pub "0") (.fresh 5) (.fresh 34) (.fresh 37) [82, 36, 39, 100],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "downlink_ran_status_transfer") [107],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "downlink_ran_status_transfer")
    [109],
  HandoverN2Plan.ue_snd_ho_confirm (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 HandoverN2Plan.m20 (.pub "0") (.fresh 0) (.fresh 5) [104],
  .input HandoverN2Plan.m26 (.sent 114),
  HandoverN2Plan.tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify (.fresh 10) (.fresh 14)
    HandoverN2Plan.m19 (.fresh 24) (.fresh 37) (.fresh 0) (.fresh 18) [68, 39, 83, 111, 116],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "handover_notify") [120],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "handover_notify") [122],
  HandoverN2Plan.cn_rcv_ho_notify (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m7
    HandoverN2Plan.m19 (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0") (.fresh 5) (.fresh 37)
    [106, 39, 124],
  HandoverN2Plan.ue_snd_registration_req (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 HandoverN2Plan.m20 (.pub "0") (.fresh 0) (.fresh 5) [113],
  .input HandoverN2Plan.m28 (.sent 129),
  HandoverN2Plan.tran_fwd_registration_req (.fresh 10) (.fresh 14) HandoverN2Plan.m19 (.fresh 37) (.fresh 0)
    (.fresh 23) [118, 39, 131],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m27 [134],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m27 [136],
  HandoverN2Plan.cn_snd_identity_req_suci (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m7
    HandoverN2Plan.m19 (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0") (.fresh 5) (.fresh 37)
    (.fresh 23) [126, 39, 138],
  .input HandoverN2Plan.m30 (.sent 141),
  HandoverN2Plan.ue_rcv_identity_req_suci_snd_rsp (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 HandoverN2Plan.m20 (.pub "0") (.fresh 0) (.fresh 5) (.fresh 4)
    HandoverN2Plan.m31 (.fresh 144) [128, 7, 8, 143],
  .input HandoverN2Plan.m36 (.sent 147),
  HandoverN2Plan.cn_rcv_identity_rsp_suci_snd_identity_req_pei (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) HandoverN2Plan.m33 [140, 149],
  .input HandoverN2Plan.m38 (.sent 152),
  HandoverN2Plan.ue_rcv_identity_req_pei_snd_rsp (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 HandoverN2Plan.m20 (.pub "0") (.fresh 0) (.fresh 5) (.fresh 19)
    [146, 21, 154],
  .input HandoverN2Plan.m40 (.sent 157),
  HandoverN2Plan.cn_rcv_identity_rsp_pei_snd_registration_accept (.fresh 10) (.fresh 14) (.fresh 0)
    (.fresh 22) HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20
    (.pub "0") (.fresh 5) (.fresh 19) [151, 159],
  .input HandoverN2Plan.m41 (.sent 162),
  HandoverN2Plan.ue_rcv_registration_accept_snd_registration_complete_1 (.fresh 14) (.fresh 18) (.fresh 23)
    (.fresh 22) (.fresh 22) HandoverN2Plan.m7 HandoverN2Plan.m19 HandoverN2Plan.m20 (.pub "0") (.fresh 0)
    (.fresh 5) [156, 164],
  .input HandoverN2Plan.m42 (.sent 167),
  HandoverN2Plan.cn_rcv_registration_complete_snd_rrc_iai (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 37) (.fresh 18) [161, 39, 119, 169],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "rrc_inactive_assistance_information")
    [173],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14)
    (.pub "rrc_inactive_assistance_information") [175],
  HandoverN2Plan.tran_rcv_rrc_iai (.fresh 10) (.fresh 14) HandoverN2Plan.m19 (.fresh 37) (.fresh 0)
    [133, 39, 177],
  HandoverN2Plan.cn_snd_ue_context_release_cmd (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 34) [171, 36],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "ue_context_release_command") [182],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "ue_context_release_command") [184],
  HandoverN2Plan.sran_rcv_ue_context_release_cmd_snd_complete (.fresh 10) HandoverN2Plan.m1 (.fresh 34)
    (.fresh 0) [94, 36, 186],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "ue_context_release_complete") [188],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "ue_context_release_complete") [190],
  HandoverN2Plan.cn_rcv_ue_context_release_complete (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 34) (.fresh 18) [181, 36, 172, 192]
]

run_cmd HandoverSteps.replay itinerary

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s70 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_new_kamf_id_req_proof : executability_new_kamf_id_req := by
  apply (semantics_iff executability_new_kamf_id_req.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s70, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s70) (by native_decide)⟩

end «5G_n2_handover».Replay
