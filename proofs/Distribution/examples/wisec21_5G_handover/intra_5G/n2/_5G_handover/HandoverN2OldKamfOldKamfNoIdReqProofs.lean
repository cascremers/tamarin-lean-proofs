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
  HandoverN2Plan.cn_fwd_ho_req_hkd_old_kamf (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m0
    (.fresh 24) HandoverN2Plan.m6 (.pub "0") (.fresh 5) (.fresh 34) (.fresh 37) (.fresh 18) (.fresh 49)
    [33, 36, 39, 30, 46, 48],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m96 [56],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m96 [58],
  .input (.pub "0") (.pub "0"),
  .input HandoverN2Plan.m73 (.app "union" [.pub "1", .pub "0"]),
  HandoverN2Plan.tran_rcv_ho_req_snd_ack (.fresh 10) (.fresh 14) (.fresh 24) (.fresh 0) (.fresh 18)
    (.fresh 37) HandoverN2Plan.m92 HandoverN2Plan.m73 (.pub "0") HandoverN2Plan.m2 [54, 39, 60, 62, 64],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m99 [68],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m99 [70],
  HandoverN2Plan.cn_rcv_ho_req_ack (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m0
    HandoverN2Plan.m100 HandoverN2Plan.m74 (.fresh 24) (.fresh 49) HandoverN2Plan.m92 HandoverN2Plan.m73
    (.fresh 5) (.fresh 37) HandoverN2Plan.m14 [51, 39, 72],
  .input (.pub "0") (.pub "0"),
  .input HandoverN2Plan.m73 (.app "union" [.pub "1", .pub "0"]),
  HandoverN2Plan.cn_snd_ho_cmd (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m0
    HandoverN2Plan.m100 (.pub "0") (.fresh 24) (.fresh 49) HandoverN2Plan.m92 HandoverN2Plan.m73 (.fresh 5)
    (.fresh 18) (.fresh 34) [74, 67, 36, 76, 78],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m101 [82],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m101 [84],
  .input (.pub "0") (.pub "0"),
  .input HandoverN2Plan.m73 (.app "union" [.pub "1", .pub "0"]),
  HandoverN2Plan.sran_fwd_ho_cmd_snd_uplink_ran_status_transfer (.fresh 10) (.fresh 14) HandoverN2Plan.m1
    (.fresh 24) (.fresh 34) (.fresh 0) HandoverN2Plan.m73 (.pub "0") HandoverN2Plan.m14 [41, 36, 86, 88, 90],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "uplink_ran_status_transfer") [93],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "uplink_ran_status_transfer") [96],
  .input HandoverN2Plan.m105 (.sent 94),
  HandoverN2Plan.ue_rcv_ho_cmd_old_kamf (.fresh 10) (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22)
    (.fresh 22) HandoverN2Plan.m0 HandoverN2Plan.m1 HandoverN2Plan.m1 (.pub "0") (.fresh 0) (.fresh 5)
    (.fresh 19) [32, 21, 100],
  HandoverN2Plan.cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer (.fresh 10) (.fresh 14)
    (.fresh 0) (.fresh 22) HandoverN2Plan.m0 HandoverN2Plan.m100 (.fresh 24) (.fresh 49) HandoverN2Plan.m92
    HandoverN2Plan.m73 (.fresh 5) (.fresh 34) (.fresh 37) [80, 36, 39, 98],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "downlink_ran_status_transfer") [105],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "downlink_ran_status_transfer")
    [107],
  HandoverN2Plan.ue_snd_ho_confirm (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 22)
    HandoverN2Plan.m0 HandoverN2Plan.m100 HandoverN2Plan.m92 HandoverN2Plan.m73 (.fresh 0) (.fresh 5) [102],
  .input HandoverN2Plan.m106 (.sent 112),
  HandoverN2Plan.tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify (.fresh 10) (.fresh 14)
    HandoverN2Plan.m100 (.fresh 24) (.fresh 37) (.fresh 0) (.fresh 18) [66, 39, 81, 109, 114],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "handover_notify") [118],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "handover_notify") [120],
  HandoverN2Plan.cn_rcv_ho_notify (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22) HandoverN2Plan.m0
    HandoverN2Plan.m100 (.fresh 24) (.fresh 49) HandoverN2Plan.m92 HandoverN2Plan.m73 (.fresh 5) (.fresh 37)
    [104, 39, 122],
  HandoverN2Plan.ue_snd_registration_req (.fresh 14) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 22)
    HandoverN2Plan.m0 HandoverN2Plan.m100 HandoverN2Plan.m92 HandoverN2Plan.m73 (.fresh 0) (.fresh 5) [111],
  .input HandoverN2Plan.m107 (.sent 127),
  HandoverN2Plan.tran_fwd_registration_req (.fresh 10) (.fresh 14) HandoverN2Plan.m100 (.fresh 37) (.fresh 0)
    (.fresh 23) [116, 39, 129],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m27 [132],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m27 [134],
  HandoverN2Plan.cn_rcv_registration_req_snd_registration_accept (.fresh 10) (.fresh 14) (.fresh 0)
    (.fresh 22) HandoverN2Plan.m0 HandoverN2Plan.m100 (.fresh 24) (.fresh 49) HandoverN2Plan.m92
    HandoverN2Plan.m73 (.fresh 5) (.fresh 37) (.fresh 23) [124, 39, 136],
  .input HandoverN2Plan.m116 (.sent 139),
  HandoverN2Plan.ue_rcv_registration_accept_snd_registration_complete_2 (.fresh 14) (.fresh 18) (.fresh 23)
    (.fresh 22) (.fresh 22) HandoverN2Plan.m0 HandoverN2Plan.m100 HandoverN2Plan.m92 HandoverN2Plan.m73
    (.fresh 0) (.fresh 5) [126, 141],
  .input HandoverN2Plan.m117 (.sent 144),
  HandoverN2Plan.cn_rcv_registration_complete_snd_rrc_iai (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m0 HandoverN2Plan.m100 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m92
    HandoverN2Plan.m73 (.fresh 5) (.fresh 37) (.fresh 18) [138, 39, 117, 146],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "rrc_inactive_assistance_information")
    [150],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14)
    (.pub "rrc_inactive_assistance_information") [152],
  HandoverN2Plan.tran_rcv_rrc_iai (.fresh 10) (.fresh 14) HandoverN2Plan.m100 (.fresh 37) (.fresh 0)
    [131, 39, 154],
  HandoverN2Plan.cn_snd_ue_context_release_cmd (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m0 HandoverN2Plan.m100 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m92
    HandoverN2Plan.m73 (.fresh 5) (.fresh 34) [148, 36],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "ue_context_release_command") [159],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "ue_context_release_command") [161],
  HandoverN2Plan.sran_rcv_ue_context_release_cmd_snd_complete (.fresh 10) HandoverN2Plan.m1 (.fresh 34)
    (.fresh 0) [92, 36, 163],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "ue_context_release_complete") [165],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "ue_context_release_complete") [167],
  HandoverN2Plan.cn_rcv_ue_context_release_complete (.fresh 10) (.fresh 14) (.fresh 0) (.fresh 22)
    HandoverN2Plan.m0 HandoverN2Plan.m100 (.fresh 23) (.fresh 24) (.fresh 49) HandoverN2Plan.m92
    HandoverN2Plan.m73 (.fresh 5) (.fresh 34) (.fresh 18) [158, 36, 149, 169],
  HandoverN2Plan.init_next_handover (.fresh 10) (.fresh 14) (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22)
    (.fresh 0) (.fresh 5) HandoverN2Plan.m0 (.fresh 49) (.fresh 19) (.fresh 173) [156, 143, 171, 12, 21, 55],
  HandoverN2Plan.sran_snd_ho_req (.fresh 14) (.fresh 10) HandoverN2Plan.m119 (.fresh 49) (.fresh 37)
    (.fresh 0) [180, 39],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m48 [185],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) HandoverN2Plan.m48 [187],
  .input (.pub "0") (.pub "0"),
  HandoverN2Plan.cn_fwd_ho_req_hkd_old_kamf (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173)
    HandoverN2Plan.m118 (.fresh 49) HandoverN2Plan.m120 (.pub "0") (.fresh 5) (.fresh 37) (.fresh 34)
    (.fresh 18) (.fresh 192) [182, 39, 36, 179, 189, 191],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m134 [199],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) HandoverN2Plan.m134 [201],
  .input (.pub "0") (.pub "0"),
  .input HandoverN2Plan.m73 (.app "union" [.pub "1", .pub "0"]),
  HandoverN2Plan.tran_rcv_ho_req_snd_ack (.fresh 14) (.fresh 10) (.fresh 49) (.fresh 0) (.fresh 18)
    (.fresh 34) HandoverN2Plan.m132 HandoverN2Plan.m73 (.pub "0") HandoverN2Plan.m45 [197, 36, 203, 205, 207],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m81 [211],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m81 [213],
  HandoverN2Plan.cn_rcv_ho_req_ack (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173) HandoverN2Plan.m118
    HandoverN2Plan.m135 HandoverN2Plan.m74 (.fresh 49) (.fresh 192) HandoverN2Plan.m132 HandoverN2Plan.m73
    (.fresh 5) (.fresh 34) HandoverN2Plan.m56 [194, 36, 215],
  .input (.pub "0") (.pub "0"),
  .input HandoverN2Plan.m73 (.app "union" [.pub "1", .pub "0"]),
  HandoverN2Plan.cn_snd_ho_cmd (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173) HandoverN2Plan.m118
    HandoverN2Plan.m135 (.pub "0") (.fresh 49) (.fresh 192) HandoverN2Plan.m132 HandoverN2Plan.m73 (.fresh 5)
    (.fresh 18) (.fresh 37) [217, 210, 39, 219, 221],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m83 [225],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) HandoverN2Plan.m83 [227],
  .input (.pub "0") (.pub "0"),
  .input HandoverN2Plan.m73 (.app "union" [.pub "1", .pub "0"]),
  HandoverN2Plan.sran_fwd_ho_cmd_snd_uplink_ran_status_transfer (.fresh 14) (.fresh 10) HandoverN2Plan.m119
    (.fresh 49) (.fresh 37) (.fresh 0) HandoverN2Plan.m73 (.pub "0") HandoverN2Plan.m56
    [184, 39, 229, 231, 233],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "uplink_ran_status_transfer") [236],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "uplink_ran_status_transfer") [239],
  .input HandoverN2Plan.m136 (.sent 237),
  HandoverN2Plan.ue_rcv_ho_cmd_old_kamf (.fresh 14) (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22)
    (.fresh 173) HandoverN2Plan.m118 HandoverN2Plan.m119 HandoverN2Plan.m119 (.pub "0") (.fresh 0) (.fresh 5)
    (.fresh 19) [181, 21, 243],
  HandoverN2Plan.cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer (.fresh 14) (.fresh 10)
    (.fresh 0) (.fresh 173) HandoverN2Plan.m118 HandoverN2Plan.m135 (.fresh 49) (.fresh 192)
    HandoverN2Plan.m132 HandoverN2Plan.m73 (.fresh 5) (.fresh 37) (.fresh 34) [223, 39, 36, 241],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "downlink_ran_status_transfer") [248],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "downlink_ran_status_transfer")
    [250],
  HandoverN2Plan.ue_snd_ho_confirm (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 173)
    HandoverN2Plan.m118 HandoverN2Plan.m135 HandoverN2Plan.m132 HandoverN2Plan.m73 (.fresh 0) (.fresh 5)
    [245],
  .input HandoverN2Plan.m137 (.sent 255),
  HandoverN2Plan.tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify (.fresh 14) (.fresh 10)
    HandoverN2Plan.m135 (.fresh 49) (.fresh 34) (.fresh 0) (.fresh 18) [209, 36, 224, 252, 257],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "handover_notify") [261],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) (.pub "handover_notify") [263],
  HandoverN2Plan.cn_rcv_ho_notify (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173) HandoverN2Plan.m118
    HandoverN2Plan.m135 (.fresh 49) (.fresh 192) HandoverN2Plan.m132 HandoverN2Plan.m73 (.fresh 5)
    (.fresh 34) [247, 36, 265],
  HandoverN2Plan.ue_snd_registration_req (.fresh 10) (.fresh 18) (.fresh 23) (.fresh 22) (.fresh 173)
    HandoverN2Plan.m118 HandoverN2Plan.m135 HandoverN2Plan.m132 HandoverN2Plan.m73 (.fresh 0) (.fresh 5)
    [254],
  .input HandoverN2Plan.m138 (.sent 270),
  HandoverN2Plan.tran_fwd_registration_req (.fresh 14) (.fresh 10) HandoverN2Plan.m135 (.fresh 34) (.fresh 0)
    (.fresh 23) [259, 36, 272],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m27 [275],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 10) (.fresh 0) HandoverN2Plan.m27 [277],
  HandoverN2Plan.cn_rcv_registration_req_snd_registration_accept (.fresh 14) (.fresh 10) (.fresh 0)
    (.fresh 173) HandoverN2Plan.m118 HandoverN2Plan.m135 (.fresh 49) (.fresh 192) HandoverN2Plan.m132
    HandoverN2Plan.m73 (.fresh 5) (.fresh 34) (.fresh 23) [267, 36, 279],
  .input HandoverN2Plan.m139 (.sent 282),
  HandoverN2Plan.ue_rcv_registration_accept_snd_registration_complete_2 (.fresh 10) (.fresh 18) (.fresh 23)
    (.fresh 22) (.fresh 173) HandoverN2Plan.m118 HandoverN2Plan.m135 HandoverN2Plan.m132 HandoverN2Plan.m73
    (.fresh 0) (.fresh 5) [269, 284],
  .input HandoverN2Plan.m140 (.sent 287),
  HandoverN2Plan.cn_rcv_registration_complete_snd_rrc_iai (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173)
    HandoverN2Plan.m118 HandoverN2Plan.m135 (.fresh 23) (.fresh 49) (.fresh 192) HandoverN2Plan.m132
    HandoverN2Plan.m73 (.fresh 5) (.fresh 34) (.fresh 18) [281, 36, 260, 289],
  HandoverN2Plan.send_secure (.fresh 34) (.fresh 0) (.fresh 10) (.pub "rrc_inactive_assistance_information")
    [293],
  HandoverN2Plan.receive_secure (.fresh 34) (.fresh 0) (.fresh 10)
    (.pub "rrc_inactive_assistance_information") [295],
  HandoverN2Plan.tran_rcv_rrc_iai (.fresh 14) (.fresh 10) HandoverN2Plan.m135 (.fresh 34) (.fresh 0)
    [274, 36, 297],
  HandoverN2Plan.cn_snd_ue_context_release_cmd (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173)
    HandoverN2Plan.m118 HandoverN2Plan.m135 (.fresh 23) (.fresh 49) (.fresh 192) HandoverN2Plan.m132
    HandoverN2Plan.m73 (.fresh 5) (.fresh 37) [291, 39],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "ue_context_release_command") [302],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 0) (.fresh 14) (.pub "ue_context_release_command") [304],
  HandoverN2Plan.sran_rcv_ue_context_release_cmd_snd_complete (.fresh 14) HandoverN2Plan.m119 (.fresh 37)
    (.fresh 0) [235, 39, 306],
  HandoverN2Plan.send_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "ue_context_release_complete") [308],
  HandoverN2Plan.receive_secure (.fresh 37) (.fresh 14) (.fresh 0) (.pub "ue_context_release_complete") [310],
  HandoverN2Plan.cn_rcv_ue_context_release_complete (.fresh 14) (.fresh 10) (.fresh 0) (.fresh 173)
    HandoverN2Plan.m118 HandoverN2Plan.m135 (.fresh 23) (.fresh 49) (.fresh 192) HandoverN2Plan.m132
    HandoverN2Plan.m73 (.fresh 5) (.fresh 37) (.fresh 18) [301, 39, 292, 312]
]

run_cmd HandoverSteps.replay itinerary

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s117 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_old_kamf_old_kamf_no_id_req_proof : executability_old_kamf_old_kamf_no_id_req := by
  apply (semantics_iff executability_old_kamf_old_kamf_no_id_req.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s117, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s117) (by native_decide)⟩

end «5G_n2_handover».Replay
