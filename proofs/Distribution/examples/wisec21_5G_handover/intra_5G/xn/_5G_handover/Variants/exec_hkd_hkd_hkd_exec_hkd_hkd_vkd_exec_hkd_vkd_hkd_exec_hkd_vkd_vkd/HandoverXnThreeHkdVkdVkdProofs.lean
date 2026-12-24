import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.Variants.exec_hkd_hkd_hkd_exec_hkd_hkd_vkd_exec_hkd_vkd_hkd_exec_hkd_vkd_vkd.Theory
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.Shared.HandoverXnPlan

set_option tamarin.corpusLemmas true

#tamarin_dylean «5G_xn_handover_exec_hkd_hkd_hkd_exec_hkd_hkd_vkd_exec_hkd_vkd_hkd_exec_hkd_vkd_vkd».deep as «5G_xn_handover_exec_hkd_hkd_hkd_exec_hkd_hkd_vkd_exec_hkd_vkd_hkd_exec_hkd_vkd_vkd».Replay
namespace «5G_xn_handover_exec_hkd_hkd_hkd_exec_hkd_hkd_vkd_exec_hkd_vkd_hkd_exec_hkd_vkd_vkd».Replay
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
    (.fresh 15) HandoverXnPlan.m0 HandoverXnPlan.m2 HandoverXnPlan.m1 (.pub "0") (.fresh 0) [128, 14, 143],
  HandoverXnPlan.init_next_handover (.fresh 8) (.fresh 4) HandoverXnPlan.m2 (.fresh 53) (.fresh 12)
    (.fresh 17) (.fresh 15) (.fresh 0) (.fresh 109) (.fresh 146) [133, 145, 140, 113],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.sran_snd_ho_req_vkd (.fresh 8) (.fresh 4) HandoverXnPlan.m26 (.fresh 53) HandoverXnPlan.m27
    (.pub "0") (.fresh 109) (.fresh 158) [153, 30, 157],
  HandoverXnPlan.send_secure (.fresh 158) (.fresh 8) (.fresh 4) HandoverXnPlan.m52 [161],
  HandoverXnPlan.receive_secure (.fresh 158) (.fresh 8) (.fresh 4) HandoverXnPlan.m52 [163],
  .input HandoverXnPlan.m19 (.app "union" [.pub "1", .pub "0"]),
  HandoverXnPlan.tran_rcv_ho_req_snd_ack (.fresh 8) (.fresh 4) (.fresh 109) (.fresh 0) (.fresh 12)
    (.fresh 158) HandoverXnPlan.m48 HandoverXnPlan.m19 (.fresh 53) (.fresh 168) [152, 30, 165, 167],
  HandoverXnPlan.send_secure (.fresh 158) (.fresh 4) (.fresh 8) HandoverXnPlan.m54 [172],
  HandoverXnPlan.receive_secure (.fresh 158) (.fresh 4) (.fresh 8) HandoverXnPlan.m54 [174],
  HandoverXnPlan.sran_rcv_ho_req_ack (.fresh 8) (.fresh 4) HandoverXnPlan.m26 HandoverXnPlan.m48 (.fresh 53)
    HandoverXnPlan.m19 (.fresh 158) (.fresh 168) [160, 176],
  HandoverXnPlan.sran_snd_ran_init_and_sn_status_transfer (.fresh 8) (.fresh 4) HandoverXnPlan.m26
    HandoverXnPlan.m48 (.fresh 168) HandoverXnPlan.m19 (.fresh 158) [178],
  HandoverXnPlan.send_secure (.fresh 158) (.fresh 8) (.fresh 4) (.pub "sn_status_transfer") [181],
  HandoverXnPlan.receive_secure (.fresh 158) (.fresh 8) (.fresh 4) (.pub "sn_status_transfer") [184],
  .input HandoverXnPlan.m58 (.sent 182),
  HandoverXnPlan.ue_rcv_ran_init_vkd (.fresh 8) (.fresh 4) (.fresh 12) (.fresh 17) (.fresh 15) (.fresh 146)
    HandoverXnPlan.m25 HandoverXnPlan.m26 HandoverXnPlan.m26 (.pub "0") (.fresh 0) (.fresh 168)
    [154, 14, 188],
  HandoverXnPlan.ue_snd_ran_completion (.fresh 8) (.fresh 4) (.fresh 12) (.fresh 17) (.fresh 15) (.fresh 146)
    HandoverXnPlan.m25 HandoverXnPlan.m48 HandoverXnPlan.m27 HandoverXnPlan.m19 [190],
  .input HandoverXnPlan.m59 (.sent 194),
  HandoverXnPlan.tran_rcv_sn_status_transfer_and_ran_completion (.fresh 8) (.fresh 4) HandoverXnPlan.m48
    (.fresh 168) (.fresh 109) HandoverXnPlan.m19 (.fresh 158) (.fresh 0) (.fresh 12) [170, 171, 186, 196],
  HandoverXnPlan.tran_snd_n2_path_switch_req (.fresh 8) (.fresh 4) HandoverXnPlan.m48 (.fresh 168)
    (.fresh 109) HandoverXnPlan.m19 (.fresh 158) (.fresh 31) (.fresh 0) [198, 34],
  HandoverXnPlan.send_secure (.fresh 31) (.fresh 4) (.fresh 0) HandoverXnPlan.m42 [202],
  HandoverXnPlan.receive_secure (.fresh 31) (.fresh 4) (.fresh 0) HandoverXnPlan.m42 [204],
  HandoverXnPlan.cn_rcv_n2_path_switch_req_snd_n3_end_marker (.fresh 8) (.fresh 4) (.fresh 0) (.fresh 146)
    HandoverXnPlan.m25 (.fresh 109) HandoverXnPlan.m27 (.pub "0") (.fresh 12) (.fresh 31) (.fresh 37)
    [155, 199, 34, 40, 206],
  HandoverXnPlan.send_secure (.fresh 37) (.fresh 0) (.fresh 8) (.pub "n3_end_marker") [209],
  HandoverXnPlan.receive_secure (.fresh 37) (.fresh 0) (.fresh 8) (.pub "n3_end_marker") [212],
  HandoverXnPlan.sran_fwd_n3_end_marker (.fresh 8) (.fresh 4) HandoverXnPlan.m26 HandoverXnPlan.m48
    (.fresh 158) (.fresh 37) (.fresh 0) [180, 40, 214],
  HandoverXnPlan.send_secure (.fresh 158) (.fresh 8) (.fresh 4) (.pub "n3_end_marker") [217],
  HandoverXnPlan.receive_secure (.fresh 158) (.fresh 8) (.fresh 4) (.pub "n3_end_marker") [219],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.cn_snd_n2_path_switch_req_ack (.fresh 8) (.fresh 4) (.fresh 0) (.fresh 146)
    HandoverXnPlan.m25 (.fresh 109) HandoverXnPlan.m27 (.pub "0") (.fresh 31) (.fresh 12) (.fresh 224)
    [208, 34, 210, 151, 223],
  HandoverXnPlan.send_secure (.fresh 31) (.fresh 0) (.fresh 4) HandoverXnPlan.m45 [229],
  HandoverXnPlan.receive_secure (.fresh 31) (.fresh 0) (.fresh 4) HandoverXnPlan.m45 [231],
  HandoverXnPlan.tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources (.fresh 8) (.fresh 4)
    HandoverXnPlan.m48 (.fresh 168) HandoverXnPlan.m19 (.fresh 158) (.fresh 31) (.fresh 0) HandoverXnPlan.m43
    HandoverXnPlan.m19 [201, 34, 221, 233],
  HandoverXnPlan.send_secure (.fresh 158) (.fresh 4) (.fresh 8) (.pub "release_resources") [236],
  HandoverXnPlan.receive_secure (.fresh 158) (.fresh 4) (.fresh 8) (.pub "release_resources") [238],
  HandoverXnPlan.sran_receve_release_resources (.fresh 8) (.fresh 4) HandoverXnPlan.m26 HandoverXnPlan.m48
    (.fresh 158) [216, 240],
  HandoverXnPlan.ue_snd_registration_req (.fresh 8) (.fresh 4) (.fresh 12) (.fresh 17) (.fresh 15)
    (.fresh 146) HandoverXnPlan.m25 HandoverXnPlan.m48 HandoverXnPlan.m27 HandoverXnPlan.m19 [193],
  .input HandoverXnPlan.m60 (.sent 244),
  HandoverXnPlan.tran_fwd_registration_req (.fresh 8) (.fresh 4) HandoverXnPlan.m48 (.fresh 168)
    HandoverXnPlan.m43 HandoverXnPlan.m19 (.fresh 158) (.fresh 31) (.fresh 0) (.fresh 17) [235, 34, 246],
  HandoverXnPlan.send_secure (.fresh 31) (.fresh 4) (.fresh 0) HandoverXnPlan.m22 [249],
  HandoverXnPlan.receive_secure (.fresh 31) (.fresh 4) (.fresh 0) HandoverXnPlan.m22 [251],
  HandoverXnPlan.cn_rcv_registration_req_registration_accept (.fresh 4) (.fresh 0) (.fresh 146)
    HandoverXnPlan.m25 (.fresh 224) HandoverXnPlan.m43 HandoverXnPlan.m19 (.fresh 31) (.fresh 17)
    [226, 34, 253],
  .input HandoverXnPlan.m47 (.sent 256),
  HandoverXnPlan.ue_rcv_registration_accept (.fresh 8) (.fresh 4) (.fresh 12) (.fresh 17) (.fresh 15)
    (.fresh 146) HandoverXnPlan.m25 HandoverXnPlan.m48 HandoverXnPlan.m27 HandoverXnPlan.m19 (.fresh 0)
    [243, 14, 258],
  HandoverXnPlan.init_next_handover (.fresh 4) (.fresh 8) HandoverXnPlan.m48 (.fresh 168) (.fresh 12)
    (.fresh 17) (.fresh 15) (.fresh 0) (.fresh 224) (.fresh 261) [248, 260, 255, 228],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.sran_snd_ho_req_vkd (.fresh 4) (.fresh 8) HandoverXnPlan.m62 (.fresh 168) HandoverXnPlan.m63
    (.pub "0") (.fresh 224) (.fresh 273) [268, 29, 272],
  HandoverXnPlan.send_secure (.fresh 273) (.fresh 4) (.fresh 8) HandoverXnPlan.m88 [276],
  HandoverXnPlan.receive_secure (.fresh 273) (.fresh 4) (.fresh 8) HandoverXnPlan.m88 [278],
  .input HandoverXnPlan.m19 (.app "union" [.pub "1", .pub "0"]),
  HandoverXnPlan.tran_rcv_ho_req_snd_ack (.fresh 4) (.fresh 8) (.fresh 224) (.fresh 0) (.fresh 12)
    (.fresh 273) HandoverXnPlan.m84 HandoverXnPlan.m19 (.fresh 168) (.fresh 283) [267, 29, 280, 282],
  HandoverXnPlan.send_secure (.fresh 273) (.fresh 8) (.fresh 4) HandoverXnPlan.m90 [287],
  HandoverXnPlan.receive_secure (.fresh 273) (.fresh 8) (.fresh 4) HandoverXnPlan.m90 [289],
  HandoverXnPlan.sran_rcv_ho_req_ack (.fresh 4) (.fresh 8) HandoverXnPlan.m62 HandoverXnPlan.m84 (.fresh 168)
    HandoverXnPlan.m19 (.fresh 273) (.fresh 283) [275, 291],
  HandoverXnPlan.sran_snd_ran_init_and_sn_status_transfer (.fresh 4) (.fresh 8) HandoverXnPlan.m62
    HandoverXnPlan.m84 (.fresh 283) HandoverXnPlan.m19 (.fresh 273) [293],
  HandoverXnPlan.send_secure (.fresh 273) (.fresh 4) (.fresh 8) (.pub "sn_status_transfer") [296],
  HandoverXnPlan.receive_secure (.fresh 273) (.fresh 4) (.fresh 8) (.pub "sn_status_transfer") [299],
  .input HandoverXnPlan.m94 (.sent 297),
  HandoverXnPlan.ue_rcv_ran_init_vkd (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15) (.fresh 261)
    HandoverXnPlan.m61 HandoverXnPlan.m62 HandoverXnPlan.m62 (.pub "0") (.fresh 0) (.fresh 283)
    [269, 14, 303],
  HandoverXnPlan.ue_snd_ran_completion (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15) (.fresh 261)
    HandoverXnPlan.m61 HandoverXnPlan.m84 HandoverXnPlan.m63 HandoverXnPlan.m19 [305],
  .input HandoverXnPlan.m95 (.sent 309),
  HandoverXnPlan.tran_rcv_sn_status_transfer_and_ran_completion (.fresh 4) (.fresh 8) HandoverXnPlan.m84
    (.fresh 283) (.fresh 224) HandoverXnPlan.m19 (.fresh 273) (.fresh 0) (.fresh 12) [285, 286, 301, 311],
  HandoverXnPlan.tran_snd_n2_path_switch_req (.fresh 4) (.fresh 8) HandoverXnPlan.m84 (.fresh 283)
    (.fresh 224) HandoverXnPlan.m19 (.fresh 273) (.fresh 36) (.fresh 0) [313, 39],
  HandoverXnPlan.send_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m78 [317],
  HandoverXnPlan.receive_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m78 [319],
  HandoverXnPlan.cn_rcv_n2_path_switch_req_snd_n3_end_marker (.fresh 4) (.fresh 8) (.fresh 0) (.fresh 261)
    HandoverXnPlan.m61 (.fresh 224) HandoverXnPlan.m63 (.pub "0") (.fresh 12) (.fresh 36) (.fresh 32)
    [270, 314, 39, 35, 321],
  HandoverXnPlan.send_secure (.fresh 32) (.fresh 0) (.fresh 4) (.pub "n3_end_marker") [324],
  HandoverXnPlan.receive_secure (.fresh 32) (.fresh 0) (.fresh 4) (.pub "n3_end_marker") [327],
  HandoverXnPlan.sran_fwd_n3_end_marker (.fresh 4) (.fresh 8) HandoverXnPlan.m62 HandoverXnPlan.m84
    (.fresh 273) (.fresh 32) (.fresh 0) [295, 35, 329],
  HandoverXnPlan.send_secure (.fresh 273) (.fresh 4) (.fresh 8) (.pub "n3_end_marker") [332],
  HandoverXnPlan.receive_secure (.fresh 273) (.fresh 4) (.fresh 8) (.pub "n3_end_marker") [334],
  .input (.pub "0") (.pub "0"),
  HandoverXnPlan.cn_snd_n2_path_switch_req_ack (.fresh 4) (.fresh 8) (.fresh 0) (.fresh 261)
    HandoverXnPlan.m61 (.fresh 224) HandoverXnPlan.m63 (.pub "0") (.fresh 36) (.fresh 12) (.fresh 339)
    [323, 39, 325, 266, 338],
  HandoverXnPlan.send_secure (.fresh 36) (.fresh 0) (.fresh 8) HandoverXnPlan.m81 [344],
  HandoverXnPlan.receive_secure (.fresh 36) (.fresh 0) (.fresh 8) HandoverXnPlan.m81 [346],
  HandoverXnPlan.tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources (.fresh 4) (.fresh 8)
    HandoverXnPlan.m84 (.fresh 283) HandoverXnPlan.m19 (.fresh 273) (.fresh 36) (.fresh 0) HandoverXnPlan.m79
    HandoverXnPlan.m19 [316, 39, 336, 348],
  HandoverXnPlan.send_secure (.fresh 273) (.fresh 8) (.fresh 4) (.pub "release_resources") [351],
  HandoverXnPlan.receive_secure (.fresh 273) (.fresh 8) (.fresh 4) (.pub "release_resources") [353],
  HandoverXnPlan.sran_receve_release_resources (.fresh 4) (.fresh 8) HandoverXnPlan.m62 HandoverXnPlan.m84
    (.fresh 273) [331, 355],
  HandoverXnPlan.ue_snd_registration_req (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15)
    (.fresh 261) HandoverXnPlan.m61 HandoverXnPlan.m84 HandoverXnPlan.m63 HandoverXnPlan.m19 [308],
  .input HandoverXnPlan.m96 (.sent 359),
  HandoverXnPlan.tran_fwd_registration_req (.fresh 4) (.fresh 8) HandoverXnPlan.m84 (.fresh 283)
    HandoverXnPlan.m79 HandoverXnPlan.m19 (.fresh 273) (.fresh 36) (.fresh 0) (.fresh 17) [350, 39, 361],
  HandoverXnPlan.send_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m22 [364],
  HandoverXnPlan.receive_secure (.fresh 36) (.fresh 8) (.fresh 0) HandoverXnPlan.m22 [366],
  HandoverXnPlan.cn_rcv_registration_req_registration_accept (.fresh 8) (.fresh 0) (.fresh 261)
    HandoverXnPlan.m61 (.fresh 339) HandoverXnPlan.m79 HandoverXnPlan.m19 (.fresh 36) (.fresh 17)
    [341, 39, 368],
  .input HandoverXnPlan.m83 (.sent 371),
  HandoverXnPlan.ue_rcv_registration_accept (.fresh 4) (.fresh 8) (.fresh 12) (.fresh 17) (.fresh 15)
    (.fresh 261) HandoverXnPlan.m61 HandoverXnPlan.m84 HandoverXnPlan.m63 HandoverXnPlan.m19 (.fresh 0)
    [358, 14, 373]
]

run_cmd HandoverSteps.replay itinerary

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s136 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_hkd_vkd_vkd_proof : executability_hkd_vkd_vkd := by
  apply (semantics_iff executability_hkd_vkd_vkd.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s136, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s136) (by native_decide)⟩

end «5G_xn_handover_exec_hkd_hkd_hkd_exec_hkd_hkd_vkd_exec_hkd_vkd_hkd_exec_hkd_vkd_vkd».Replay
