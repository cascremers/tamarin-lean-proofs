import Distribution.examples.wisec21_5G_handover.intra_5G.Shared.HandoverSteps

/-! Terms and rule bindings for the N2 handover certificates.
Fresh numbers refer to trace positions. Repeated handovers reuse the same
state layout with new keys and session identifiers. -/

namespace HandoverN2Plan
open Tamarin HandoverSteps

def m0 : GTerm := .app "KDF" [(.fresh 22), (.fresh 18)]
def m1 : GTerm := .app "KDF" [m0, (.pub "MAX_NAS_COUNT")]
def m2 : GTerm := .app "pair" [(.pub "SRAN"), (.fresh 10)]
def m3 : GTerm := .app "pair" [m2, (.fresh 24)]
def m4 : GTerm := .app "pair" [(.fresh 14), m3]
def m5 : GTerm := .app "pair" [(.pub "ho_req"), m4]
def m6 : GTerm := .app "KDF" [m0, m1]
def m7 : GTerm := .app "KDF" [m0, (.pub "0x01")]
def m8 : GTerm := .app "KDF" [m7, (.pub "MAX_NAS_COUNT")]
def m9 : GTerm := .app "pair" [(.pub "NASC"), (.pub "1")]
def m10 : GTerm := .app "pair" [m9, m3]
def m11 : GTerm := .app "pair" [(.pub "0"), m10]
def m12 : GTerm := .app "pair" [m8, m11]
def m13 : GTerm := .app "pair" [(.pub "ho_req"), m12]
def m14 : GTerm := .app "pair" [(.pub "TRAN"), (.fresh 14)]
def m15 : GTerm := .app "pair" [m14, (.fresh 24)]
def m16 : GTerm := .app "pair" [m9, m15]
def m17 : GTerm := .app "pair" [(.pub "0"), m16]
def m18 : GTerm := .app "pair" [(.pub "ho_req_ack"), m17]
def m19 : GTerm := .app "KDF" [m8, (.fresh 14)]
def m20 : GTerm := .app "KDF" [m7, m8]
def m21 : GTerm := .app "pair" [(.pub "ho_cmd"), m17]
def m22 : GTerm := .app "pair" [m9, m14]
def m23 : GTerm := .app "pair" [(.pub "0"), m22]
def m24 : GTerm := .app "pair" [(.pub "ho_cmd"), m23]
def m25 : GTerm := .app "senc" [m24, m1]
def m26 : GTerm := .app "senc" [(.pub "handover_confirm"), m19]
def m27 : GTerm := .app "pair" [(.pub "MRU"), (.fresh 23)]
def m28 : GTerm := .app "senc" [m27, m19]
def m29 : GTerm := .app "pair" [(.pub "identity_request"), (.pub "suci")]
def m30 : GTerm := .app "senc" [m29, m7]
def m31 : GTerm := .app "pk" [(.fresh 4)]
def m32 : GTerm := .app "pair" [(.fresh 18), (.fresh 144)]
def m33 : GTerm := .app "aenc" [m32, m31]
def m34 : GTerm := .app "pair" [m33, (.fresh 5)]
def m35 : GTerm := .app "pair" [(.pub "identity_response"), m34]
def m36 : GTerm := .app "senc" [m35, m7]
def m37 : GTerm := .app "pair" [(.pub "identity_request"), (.pub "pei")]
def m38 : GTerm := .app "senc" [m37, m7]
def m39 : GTerm := .app "pair" [(.pub "identity_response"), (.fresh 19)]
def m40 : GTerm := .app "senc" [m39, m7]
def m41 : GTerm := .app "senc" [(.pub "registration_accept"), m7]
def m42 : GTerm := .app "senc" [(.pub "registration_complete"), m7]
def m43 : GTerm := .app "KDF" [(.fresh 175), (.fresh 18)]
def m44 : GTerm := .app "KDF" [m43, (.pub "MAX_NAS_COUNT")]
def m45 : GTerm := .app "pair" [(.pub "SRAN"), (.fresh 14)]
def m46 : GTerm := .app "pair" [m45, (.fresh 49)]
def m47 : GTerm := .app "pair" [(.fresh 10), m46]
def m48 : GTerm := .app "pair" [(.pub "ho_req"), m47]
def m49 : GTerm := .app "KDF" [m43, m44]
def m50 : GTerm := .app "KDF" [m43, (.pub "0x01")]
def m51 : GTerm := .app "KDF" [m50, (.pub "MAX_NAS_COUNT")]
def m52 : GTerm := .app "pair" [m9, m46]
def m53 : GTerm := .app "pair" [(.pub "0"), m52]
def m54 : GTerm := .app "pair" [m51, m53]
def m55 : GTerm := .app "pair" [(.pub "ho_req"), m54]
def m56 : GTerm := .app "pair" [(.pub "TRAN"), (.fresh 10)]
def m57 : GTerm := .app "pair" [m56, (.fresh 49)]
def m58 : GTerm := .app "pair" [m9, m57]
def m59 : GTerm := .app "pair" [(.pub "0"), m58]
def m60 : GTerm := .app "pair" [(.pub "ho_req_ack"), m59]
def m61 : GTerm := .app "KDF" [m51, (.fresh 10)]
def m62 : GTerm := .app "KDF" [m50, m51]
def m63 : GTerm := .app "pair" [(.pub "ho_cmd"), m59]
def m64 : GTerm := .app "pair" [m9, m56]
def m65 : GTerm := .app "pair" [(.pub "0"), m64]
def m66 : GTerm := .app "pair" [(.pub "ho_cmd"), m65]
def m67 : GTerm := .app "senc" [m66, m44]
def m68 : GTerm := .app "senc" [(.pub "handover_confirm"), m61]
def m69 : GTerm := .app "senc" [m27, m61]
def m70 : GTerm := .app "senc" [(.pub "registration_accept"), m50]
def m71 : GTerm := .app "senc" [(.pub "registration_complete"), m50]
def m72 : GTerm := .app "KDF" [m43, m49]
def m73 : GTerm := .app "union" [(.pub "1"), (.pub "0")]
def m74 : GTerm := .app "pair" [(.pub "NASC"), (.pub "0")]
def m75 : GTerm := .app "pair" [m74, m46]
def m76 : GTerm := .app "pair" [m73, m75]
def m77 : GTerm := .app "pair" [m72, m76]
def m78 : GTerm := .app "pair" [(.pub "ho_req"), m77]
def m79 : GTerm := .app "pair" [m74, m57]
def m80 : GTerm := .app "pair" [m73, m79]
def m81 : GTerm := .app "pair" [(.pub "ho_req_ack"), m80]
def m82 : GTerm := .app "KDF" [m72, (.fresh 10)]
def m83 : GTerm := .app "pair" [(.pub "ho_cmd"), m80]
def m84 : GTerm := .app "pair" [m74, m56]
def m85 : GTerm := .app "pair" [m73, m84]
def m86 : GTerm := .app "pair" [(.pub "ho_cmd"), m85]
def m87 : GTerm := .app "senc" [m86, m44]
def m88 : GTerm := .app "senc" [(.pub "handover_confirm"), m82]
def m89 : GTerm := .app "senc" [m27, m82]
def m90 : GTerm := .app "senc" [(.pub "registration_accept"), m43]
def m91 : GTerm := .app "senc" [(.pub "registration_complete"), m43]
def m92 : GTerm := .app "KDF" [m0, m6]
def m93 : GTerm := .app "pair" [m74, m3]
def m94 : GTerm := .app "pair" [m73, m93]
def m95 : GTerm := .app "pair" [m92, m94]
def m96 : GTerm := .app "pair" [(.pub "ho_req"), m95]
def m97 : GTerm := .app "pair" [m74, m15]
def m98 : GTerm := .app "pair" [m73, m97]
def m99 : GTerm := .app "pair" [(.pub "ho_req_ack"), m98]
def m100 : GTerm := .app "KDF" [m92, (.fresh 14)]
def m101 : GTerm := .app "pair" [(.pub "ho_cmd"), m98]
def m102 : GTerm := .app "pair" [m74, m14]
def m103 : GTerm := .app "pair" [m73, m102]
def m104 : GTerm := .app "pair" [(.pub "ho_cmd"), m103]
def m105 : GTerm := .app "senc" [m104, m1]
def m106 : GTerm := .app "senc" [(.pub "handover_confirm"), m100]
def m107 : GTerm := .app "senc" [m27, m100]
def m108 : GTerm := .app "senc" [m29, m0]
def m109 : GTerm := .app "pair" [(.fresh 18), (.fresh 142)]
def m110 : GTerm := .app "aenc" [m109, m31]
def m111 : GTerm := .app "pair" [m110, (.fresh 5)]
def m112 : GTerm := .app "pair" [(.pub "identity_response"), m111]
def m113 : GTerm := .app "senc" [m112, m0]
def m114 : GTerm := .app "senc" [m37, m0]
def m115 : GTerm := .app "senc" [m39, m0]
def m116 : GTerm := .app "senc" [(.pub "registration_accept"), m0]
def m117 : GTerm := .app "senc" [(.pub "registration_complete"), m0]
def m118 : GTerm := .app "KDF" [(.fresh 173), (.fresh 18)]
def m119 : GTerm := .app "KDF" [m118, (.pub "MAX_NAS_COUNT")]
def m120 : GTerm := .app "KDF" [m118, m119]
def m121 : GTerm := .app "KDF" [m118, (.pub "0x01")]
def m122 : GTerm := .app "KDF" [m121, (.pub "MAX_NAS_COUNT")]
def m123 : GTerm := .app "pair" [m122, m53]
def m124 : GTerm := .app "pair" [(.pub "ho_req"), m123]
def m125 : GTerm := .app "KDF" [m122, (.fresh 10)]
def m126 : GTerm := .app "KDF" [m121, m122]
def m127 : GTerm := .app "senc" [m66, m119]
def m128 : GTerm := .app "senc" [(.pub "handover_confirm"), m125]
def m129 : GTerm := .app "senc" [m27, m125]
def m130 : GTerm := .app "senc" [(.pub "registration_accept"), m121]
def m131 : GTerm := .app "senc" [(.pub "registration_complete"), m121]
def m132 : GTerm := .app "KDF" [m118, m120]
def m133 : GTerm := .app "pair" [m132, m76]
def m134 : GTerm := .app "pair" [(.pub "ho_req"), m133]
def m135 : GTerm := .app "KDF" [m132, (.fresh 10)]
def m136 : GTerm := .app "senc" [m86, m119]
def m137 : GTerm := .app "senc" [(.pub "handover_confirm"), m135]
def m138 : GTerm := .app "senc" [m27, m135]
def m139 : GTerm := .app "senc" [(.pub "registration_accept"), m118]
def m140 : GTerm := .app "senc" [(.pub "registration_complete"), m118]

def send_secure (v0 v1 v2 v3 : GTerm) (hs : List Nat) : Step :=
  .applyRule "send_secure" 0 [
    (⟨"cid", .fresh⟩, v0),
    (⟨"A", .msg⟩, v1),
    (⟨"B", .msg⟩, v2),
    (⟨"m", .msg⟩, v3)] hs

def receive_secure (v0 v1 v2 v3 : GTerm) (hs : List Nat) : Step :=
  .applyRule "receive_secure" 1 [
    (⟨"cid", .fresh⟩, v0),
    (⟨"A", .msg⟩, v1),
    (⟨"B", .msg⟩, v2),
    (⟨"m", .msg⟩, v3)] hs

def init_CN (v0 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_CN" 4 [
    (⟨"CN_ID", .fresh⟩, v0)] hs

def init_HN (v0 v1 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_HN" 5 [
    (⟨"sk_HN", .fresh⟩, v0),
    (⟨"HN_ID", .fresh⟩, v1)] hs

def init_RAN (v0 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_RAN" 6 [
    (⟨"RAN_ID", .fresh⟩, v0)] hs

def create_UE (v0 v1 v2 : GTerm) (hs : List Nat) : Step :=
  .applyRule "create_UE" 7 [
    (⟨"CN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"PEI", .fresh⟩, v2)] hs

def init_UE (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_UE" 8 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SUPI", .fresh⟩, v2),
    (⟨"PEI", .fresh⟩, v3),
    (⟨"CN_ID", .fresh⟩, v4),
    (⟨"HN_ID", .fresh⟩, v5),
    (⟨"sk_HN", .fresh⟩, v6),
    (⟨"K_SEAF", .fresh⟩, v7),
    (⟨"5G_GUTI", .fresh⟩, v8),
    (⟨"PDU_SESSION_ID", .fresh⟩, v9)] hs

def connect_networks_N2 (v0 v1 v2 : GTerm) (hs : List Nat) : Step :=
  .applyRule "connect_networks_N2" 9 [
    (⟨"RAN_ID", .fresh⟩, v0),
    (⟨"CN_ID", .fresh⟩, v1),
    (⟨"cid_N2", .fresh⟩, v2)] hs

def sran_snd_ho_req (v0 v1 v2 v3 v4 v5 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_snd_ho_req" 16 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"PDU_SESSION_ID", .fresh⟩, v3),
    (⟨"cid_N2", .fresh⟩, v4),
    (⟨"CN_ID", .fresh⟩, v5)] hs

def cn_fwd_ho_req_hkd_old_kamf (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_fwd_ho_req_hkd_old_kamf" 17 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v5),
    (⟨"NH", .msg⟩, v6),
    (⟨"NCC", .msg⟩, v7),
    (⟨"HN_ID", .fresh⟩, v8),
    (⟨"cid_N2_SRAN", .fresh⟩, v9),
    (⟨"cid_N2_TRAN", .fresh⟩, v10),
    (⟨"SUPI", .fresh⟩, v11),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v12)] hs

def cn_fwd_ho_req_hkd_new_kamf (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_fwd_ho_req_hkd_new_kamf" 18 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v5),
    (⟨"NH", .msg⟩, v6),
    (⟨"NCC", .msg⟩, v7),
    (⟨"HN_ID", .fresh⟩, v8),
    (⟨"SUPI", .fresh⟩, v9),
    (⟨"PEI", .fresh⟩, v10),
    (⟨"cid_N2_SRAN", .fresh⟩, v11),
    (⟨"cid_N2_TRAN", .fresh⟩, v12),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v13)] hs

def tran_rcv_ho_req_snd_ack (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_rcv_ho_req_snd_ack" 19 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"PDU_SESSION_ID", .fresh⟩, v2),
    (⟨"CN_ID", .fresh⟩, v3),
    (⟨"SUPI", .fresh⟩, v4),
    (⟨"cid_N2", .fresh⟩, v5),
    (⟨"NH", .msg⟩, v6),
    (⟨"NCC", .msg⟩, v7),
    (⟨"K_AMF_change_flag", .msg⟩, v8),
    (⟨"S2TTC", .msg⟩, v9)] hs

def cn_rcv_ho_req_ack (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_ho_req_ack" 20 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"NASC", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"cid_N2", .fresh⟩, v12),
    (⟨"T2STC", .msg⟩, v13)] hs

def cn_snd_ho_cmd (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_snd_ho_cmd" 21 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"K_AMF_change_flag", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"SUPI", .fresh⟩, v12),
    (⟨"cid_N2", .fresh⟩, v13)] hs

def sran_fwd_ho_cmd_snd_uplink_ran_status_transfer (v0 v1 v2 v3 v4 v5 v6 v7 v8 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_fwd_ho_cmd_snd_uplink_ran_status_transfer" 22 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"PDU_SESSION_ID", .fresh⟩, v3),
    (⟨"cid_N2", .fresh⟩, v4),
    (⟨"CN_ID", .fresh⟩, v5),
    (⟨"NCC", .msg⟩, v6),
    (⟨"K_AMF_change_flag", .msg⟩, v7),
    (⟨"T2STC", .msg⟩, v8)] hs

def ue_rcv_ho_cmd_old_kamf (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_ho_cmd_old_kamf" 23 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SUPI", .fresh⟩, v2),
    (⟨"5G_GUTI", .fresh⟩, v3),
    (⟨"K_SEAF_initial", .fresh⟩, v4),
    (⟨"K_SEAF", .fresh⟩, v5),
    (⟨"K_AMF", .msg⟩, v6),
    (⟨"K_gNB", .msg⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"CN_ID", .fresh⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"PEI", .fresh⟩, v12)] hs

def ue_rcv_ho_cmd_new_kamf (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_ho_cmd_new_kamf" 24 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SUPI", .fresh⟩, v2),
    (⟨"5G_GUTI", .fresh⟩, v3),
    (⟨"K_SEAF_initial", .fresh⟩, v4),
    (⟨"K_SEAF", .fresh⟩, v5),
    (⟨"K_AMF", .msg⟩, v6),
    (⟨"K_gNB", .msg⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"CN_ID", .fresh⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"PEI", .fresh⟩, v12)] hs

def cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer" 25 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v6),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10),
    (⟨"cid_N2_SRAN", .fresh⟩, v11),
    (⟨"cid_N2_TRAN", .fresh⟩, v12)] hs

def ue_snd_ho_confirm (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_snd_ho_confirm" 26 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"5G_GUTI", .fresh⟩, v2),
    (⟨"K_SEAF_initial", .fresh⟩, v3),
    (⟨"K_SEAF", .fresh⟩, v4),
    (⟨"K_AMF", .msg⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NH", .msg⟩, v7),
    (⟨"NCC", .msg⟩, v8),
    (⟨"CN_ID", .fresh⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10)] hs

def tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify (v0 v1 v2 v3 v4 v5 v6 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify" 27 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"PDU_SESSION_ID", .fresh⟩, v3),
    (⟨"cid_N2", .fresh⟩, v4),
    (⟨"CN_ID", .fresh⟩, v5),
    (⟨"SUPI", .fresh⟩, v6)] hs

def cn_rcv_ho_notify (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_ho_notify" 28 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v6),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10),
    (⟨"cid_N2", .fresh⟩, v11)] hs

def ue_snd_registration_req (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_snd_registration_req" 29 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"5G_GUTI", .fresh⟩, v2),
    (⟨"K_SEAF_initial", .fresh⟩, v3),
    (⟨"K_SEAF", .fresh⟩, v4),
    (⟨"K_AMF", .msg⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NH", .msg⟩, v7),
    (⟨"NCC", .msg⟩, v8),
    (⟨"CN_ID", .fresh⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10)] hs

def tran_fwd_registration_req (v0 v1 v2 v3 v4 v5 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_fwd_registration_req" 30 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"cid_N2", .fresh⟩, v3),
    (⟨"CN_ID", .fresh⟩, v4),
    (⟨"5G_GUTI", .msg⟩, v5)] hs

def cn_rcv_registration_req_snd_registration_accept (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_registration_req_snd_registration_accept" 31 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v6),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10),
    (⟨"cid_N2", .fresh⟩, v11),
    (⟨"5G_GUTI", .msg⟩, v12)] hs

def cn_snd_identity_req_suci (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_snd_identity_req_suci" 32 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v6),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10),
    (⟨"cid_N2", .fresh⟩, v11),
    (⟨"5G_GUTI", .msg⟩, v12)] hs

def ue_rcv_identity_req_suci_snd_rsp (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_identity_req_suci_snd_rsp" 33 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"5G_GUTI", .fresh⟩, v2),
    (⟨"K_SEAF_initial", .fresh⟩, v3),
    (⟨"K_SEAF", .fresh⟩, v4),
    (⟨"K_AMF", .msg⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NH", .msg⟩, v7),
    (⟨"NCC", .msg⟩, v8),
    (⟨"CN_ID", .fresh⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10),
    (⟨"sk_HN", .fresh⟩, v11),
    (⟨"pk_HN", .msg⟩, v12),
    (⟨"R", .fresh⟩, v13)] hs

def cn_rcv_identity_rsp_suci_snd_identity_req_pei (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_identity_rsp_suci_snd_identity_req_pei" 34 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"5G_GUTI", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"conc_supi", .msg⟩, v12)] hs

def ue_rcv_identity_req_pei_snd_rsp (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_identity_req_pei_snd_rsp" 35 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"5G_GUTI", .fresh⟩, v2),
    (⟨"K_SEAF_initial", .fresh⟩, v3),
    (⟨"K_SEAF", .fresh⟩, v4),
    (⟨"K_AMF", .msg⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NH", .msg⟩, v7),
    (⟨"NCC", .msg⟩, v8),
    (⟨"CN_ID", .fresh⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10),
    (⟨"PEI", .fresh⟩, v11)] hs

def cn_rcv_identity_rsp_pei_snd_registration_accept (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_identity_rsp_pei_snd_registration_accept" 36 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"5G_GUTI", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"PEI", .msg⟩, v12)] hs

def ue_rcv_registration_accept_snd_registration_complete_1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_registration_accept_snd_registration_complete_1" 37 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"5G_GUTI", .fresh⟩, v2),
    (⟨"K_SEAF_initial", .fresh⟩, v3),
    (⟨"K_SEAF", .fresh⟩, v4),
    (⟨"K_AMF", .msg⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NH", .msg⟩, v7),
    (⟨"NCC", .msg⟩, v8),
    (⟨"CN_ID", .fresh⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10)] hs

def ue_rcv_registration_accept_snd_registration_complete_2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_registration_accept_snd_registration_complete_2" 38 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"5G_GUTI", .fresh⟩, v2),
    (⟨"K_SEAF_initial", .fresh⟩, v3),
    (⟨"K_SEAF", .fresh⟩, v4),
    (⟨"K_AMF", .msg⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NH", .msg⟩, v7),
    (⟨"NCC", .msg⟩, v8),
    (⟨"CN_ID", .fresh⟩, v9),
    (⟨"HN_ID", .fresh⟩, v10)] hs

def cn_rcv_registration_complete_snd_rrc_iai (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_registration_complete_snd_rrc_iai" 39 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"5G_GUTI", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"cid_N2", .fresh⟩, v12),
    (⟨"SUPI", .fresh⟩, v13)] hs

def tran_rcv_rrc_iai (v0 v1 v2 v3 v4 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_rcv_rrc_iai" 40 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"cid_N2", .fresh⟩, v3),
    (⟨"CN_ID", .fresh⟩, v4)] hs

def cn_snd_ue_context_release_cmd (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_snd_ue_context_release_cmd" 41 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"5G_GUTI", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"cid_N2", .fresh⟩, v12)] hs

def sran_rcv_ue_context_release_cmd_snd_complete (v0 v1 v2 v3 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_rcv_ue_context_release_cmd_snd_complete" 42 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"K_gNB", .msg⟩, v1),
    (⟨"cid_N2", .fresh⟩, v2),
    (⟨"CN_ID", .fresh⟩, v3)] hs

def cn_rcv_ue_context_release_complete (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_ue_context_release_complete" 43 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"K_gNB_star", .msg⟩, v5),
    (⟨"5G_GUTI", .msg⟩, v6),
    (⟨"PDU_SESSION_ID_SRAN", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID_TRAN", .fresh⟩, v8),
    (⟨"NH", .msg⟩, v9),
    (⟨"NCC", .msg⟩, v10),
    (⟨"HN_ID", .fresh⟩, v11),
    (⟨"cid_N2", .fresh⟩, v12),
    (⟨"SUPI", .fresh⟩, v13)] hs

def init_next_handover (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_next_handover" 44 [
    (⟨"RAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SRAN_ID", .fresh⟩, v2),
    (⟨"SUPI", .fresh⟩, v3),
    (⟨"5G_GUTI", .fresh⟩, v4),
    (⟨"K_SEAF_initial", .fresh⟩, v5),
    (⟨"CN_ID", .fresh⟩, v6),
    (⟨"HN_ID", .fresh⟩, v7),
    (⟨"K_AMF_OLD", .msg⟩, v8),
    (⟨"PDU_SESSION_ID", .fresh⟩, v9),
    (⟨"PEI", .fresh⟩, v10),
    (⟨"K_SEAF", .fresh⟩, v11)] hs

end HandoverN2Plan
