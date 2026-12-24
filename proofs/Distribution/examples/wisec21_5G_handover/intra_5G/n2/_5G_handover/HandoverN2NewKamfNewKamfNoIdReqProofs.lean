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
  HandoverN2Plan.cn_rcv_registration_req_snd_registration_accept (.fresh 10) (.fresh 14) (.fresh 0)
    (.fresh 22) HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 37) (.fresh 23) [126, 39, 138],
  .input HandoverN2Plan.m41 (.sent 141),
  HandoverN2Plan.ue_rcv_registration_accept_snd_registration_complete_2 (.fresh 14) (.fresh 18) (.fresh 23)
    (.fresh 22) (.fresh 22) HandoverN2Plan.m7 HandoverN2Plan.m19 HandoverN2Plan.m20 (.pub "0") (.fresh 0)
    (.fresh 5) [128, 143],
  .input HandoverN2Plan.m42 (.sent 146),
  HandoverN2Plan.cn_rcv_registration_complete_snd_rrc_iai (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 37) (.fresh 18) [140, 39, 119, 148],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "rrc_inactive_assistance_information")
    [152],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14)
    (.pub "rrc_inactive_assistance_information") [154],
  HandoverN2Plan.tran_rcv_rrc_iai (.fresh 10) (.fresh 14) HandoverN2Plan.m19 (.fresh 37) (.fresh 0)
    [133, 39, 156],
  HandoverN2Plan.cn_snd_ue_context_release_cmd (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 34) [150, 36],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "ue_context_release_command") [161],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "ue_context_release_command") [163],
  HandoverN2Plan.sran_rcv_ue_context_release_cmd_snd_complete (.fresh 10) HandoverN2Plan.m1 (.fresh 34)
    (.fresh 0) [94, 36, 165],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "ue_context_release_complete") [167],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "ue_context_release_complete") [169],
  HandoverN2Plan.cn_rcv_ue_context_release_complete (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m7 HandoverN2Plan.m19 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m20 (.pub "0")
    (.fresh 5) (.fresh 34) (.fresh 18) [160, 36, 151, 171],
  HandoverN2Plan.init_next_handover (.fresh 10) (.fresh 14) (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22)
    (.fresh 0) (.fresh 5) HandoverN2Plan.m7 (.fresh 49) (.fresh 19) (.fresh 175) [158, 145, 173, 12, 21, 57],
  HandoverN2Plan.sran_snd_ho_req (.fresh 14) (.fresh 10) HandoverN2Plan.m44 (.fresh 49) (.fresh 37)
    (.fresh 0) [182, 39],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m48 [187],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m48 [189],
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.cn_fwd_ho_req_hkd_new_kamf (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175)
    HandoverN2Plan.m43 (.fresh 49) HandoverN2Plan.m49 (.pub "0") (.fresh 5) (.fresh 18) (.fresh 19)
    (.fresh 37) (.fresh 34) (.fresh 194) [184, 21, 39, 36, 181, 191, 193],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m55 [203],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m55 [205],
  .input (.pub "1") (.pub "1"),
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.tran_rcv_ho_req_snd_ack (.fresh 14) (.fresh 10) (.fresh 49) (.fresh 0) (.fresh 18)
    (.fresh 34) HandoverN2Plan.m51 (.pub "0") (.pub "1") HandoverN2Plan.m45 [201, 36, 207, 209, 211],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m60 [215],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m60 [217],
  HandoverN2Plan.cn_rcv_ho_req_ack (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175) HandoverN2Plan.m50
    HandoverN2Plan.m61 HandoverN2Plan.m9 (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0") (.fresh 5)
    (.fresh 34) HandoverN2Plan.m56 [196, 36, 219],
  .input (.pub "1") (.pub "1"),
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.cn_snd_ho_cmd (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175) HandoverN2Plan.m50
    HandoverN2Plan.m61 (.pub "1") (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0") (.fresh 5)
    (.fresh 18) (.fresh 37) [221, 214, 39, 223, 225],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m63 [229],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m63 [231],
  .input (.pub "1") (.pub "1"),
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.sran_fwd_ho_cmd_snd_uplink_ran_status_transfer (.fresh 14) (.fresh 10) HandoverN2Plan.m44
    (.fresh 49) (.fresh 37) (.fresh 0) (.pub "0") (.pub "1") HandoverN2Plan.m56 [186, 39, 233, 235, 237],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "uplink_ran_status_transfer") [240],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "uplink_ran_status_transfer") [243],
  .input HandoverN2Plan.m67 (.sent 241),
  HandoverN2Plan.ue_rcv_ho_cmd_new_kamf (.fresh 14) (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22)
    (.fresh 175) HandoverN2Plan.m43 HandoverN2Plan.m44 HandoverN2Plan.m44 (.pub "0") (.fresh 0) (.fresh 5)
    (.fresh 19) [183, 21, 247],
  HandoverN2Plan.cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer (.fresh 14) (.fresh 10)
    (.fresh 0) (.fresh 175) HandoverN2Plan.m50 HandoverN2Plan.m61 (.fresh 49) (.fresh 194) HandoverN2Plan.m62
    (.pub "0") (.fresh 5) (.fresh 37) (.fresh 34) [227, 39, 36, 245],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "downlink_ran_status_transfer") [252],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "downlink_ran_status_transfer")
    [254],
  HandoverN2Plan.ue_snd_ho_confirm (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 175)
    HandoverN2Plan.m50 HandoverN2Plan.m61 HandoverN2Plan.m62 (.pub "0") (.fresh 0) (.fresh 5) [249],
  .input HandoverN2Plan.m68 (.sent 259),
  HandoverN2Plan.tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify (.fresh 14) (.fresh 10)
    HandoverN2Plan.m61 (.fresh 49) (.fresh 34) (.fresh 0) (.fresh 18) [213, 36, 228, 256, 261],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "handover_notify") [265],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "handover_notify") [267],
  HandoverN2Plan.cn_rcv_ho_notify (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175) HandoverN2Plan.m50
    HandoverN2Plan.m61 (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0") (.fresh 5) (.fresh 34)
    [251, 36, 269],
  HandoverN2Plan.ue_snd_registration_req (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 175)
    HandoverN2Plan.m50 HandoverN2Plan.m61 HandoverN2Plan.m62 (.pub "0") (.fresh 0) (.fresh 5) [258],
  .input HandoverN2Plan.m69 (.sent 274),
  HandoverN2Plan.tran_fwd_registration_req (.fresh 14) (.fresh 10) HandoverN2Plan.m61 (.fresh 34) (.fresh 0)
    (.fresh 23) [263, 36, 276],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m27 [279],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m27 [281],
  HandoverN2Plan.cn_rcv_registration_req_snd_registration_accept (.fresh 14) (.fresh 10) (.fresh 0)
    (.fresh 175) HandoverN2Plan.m50 HandoverN2Plan.m61 (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0")
    (.fresh 5) (.fresh 34) (.fresh 23) [271, 36, 283],
  .input HandoverN2Plan.m70 (.sent 286),
  HandoverN2Plan.ue_rcv_registration_accept_snd_registration_complete_2 (.fresh 10) (.fresh 18) (.fresh 23)
    (.fresh 22) (.fresh 175) HandoverN2Plan.m50 HandoverN2Plan.m61 HandoverN2Plan.m62 (.pub "0") (.fresh 0)
    (.fresh 5) [273, 288],
  .input HandoverN2Plan.m71 (.sent 291),
  HandoverN2Plan.cn_rcv_registration_complete_snd_rrc_iai (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175)
    HandoverN2Plan.m50 HandoverN2Plan.m61 (.fresh 23) (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0")
    (.fresh 5) (.fresh 34) (.fresh 18) [285, 36, 264, 293],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "rrc_inactive_assistance_information")
    [297],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10)
    (.pub "rrc_inactive_assistance_information") [299],
  HandoverN2Plan.tran_rcv_rrc_iai (.fresh 14) (.fresh 10) HandoverN2Plan.m61 (.fresh 34) (.fresh 0)
    [278, 36, 301],
  HandoverN2Plan.cn_snd_ue_context_release_cmd (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175)
    HandoverN2Plan.m50 HandoverN2Plan.m61 (.fresh 23) (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0")
    (.fresh 5) (.fresh 37) [295, 39],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "ue_context_release_command") [306],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "ue_context_release_command") [308],
  HandoverN2Plan.sran_rcv_ue_context_release_cmd_snd_complete (.fresh 14) HandoverN2Plan.m44 (.fresh 37)
    (.fresh 0) [239, 39, 310],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "ue_context_release_complete") [312],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "ue_context_release_complete") [314],
  HandoverN2Plan.cn_rcv_ue_context_release_complete (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 175)
    HandoverN2Plan.m50 HandoverN2Plan.m61 (.fresh 23) (.fresh 49) (.fresh 194) HandoverN2Plan.m62 (.pub "0")
    (.fresh 5) (.fresh 37) (.fresh 18) [305, 39, 296, 316]
]

run_cmd HandoverSteps.replay itinerary

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s117 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_new_kamf_new_kamf_no_id_req_proof : executability_new_kamf_new_kamf_no_id_req := by
  apply (semantics_iff executability_new_kamf_new_kamf_no_id_req.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s117, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s117) (by native_decide)⟩

end «5G_n2_handover».Replay
