import Distribution.examples.wisec21_5G_handover.intra_5G.Shared.HandoverSteps

/-! Terms and rule bindings for the Xn handover certificates.
Fresh numbers refer to trace positions. Repeated handovers reuse the same
state layout with new keys and session identifiers. -/

namespace HandoverXnPlan
open Tamarin HandoverSteps

def m0 : GTerm := .app "KDF" [(.fresh 15), (.fresh 12)]
def m1 : GTerm := .app "KDF" [m0, (.pub "MAX_NAS_COUNT")]
def m2 : GTerm := .app "KDF" [m1, (.fresh 8)]
def m3 : GTerm := .app "pair" [(.fresh 16), (.fresh 18)]
def m4 : GTerm := .app "pair" [(.pub "0"), m3]
def m5 : GTerm := .app "pair" [m2, m4]
def m6 : GTerm := .app "pair" [(.fresh 8), m5]
def m7 : GTerm := .app "pair" [(.pub "ho_req"), m6]
def m8 : GTerm := .app "pair" [(.fresh 16), (.fresh 53)]
def m9 : GTerm := .app "pair" [(.pub "0"), m8]
def m10 : GTerm := .app "pair" [(.pub "ho_req_ack"), m9]
def m11 : GTerm := .app "pair" [(.pub "0"), (.fresh 53)]
def m12 : GTerm := .app "pair" [(.fresh 8), m11]
def m13 : GTerm := .app "pair" [(.pub "ho_init"), m12]
def m14 : GTerm := .app "senc" [m13, m1]
def m15 : GTerm := .app "senc" [(.pub "RRCReconfigurationComplete"), m2]
def m16 : GTerm := .app "pair" [(.pub "n2_path_switch_req"), (.fresh 18)]
def m17 : GTerm := .app "KDF" [m0, m1]
def m18 : GTerm := .app "KDF" [m0, m17]
def m19 : GTerm := .app "union" [(.pub "1"), (.pub "0")]
def m20 : GTerm := .app "pair" [m18, m19]
def m21 : GTerm := .app "pair" [(.pub "n2_path_switch_req_ack"), m20]
def m22 : GTerm := .app "pair" [(.pub "MRU"), (.fresh 17)]
def m23 : GTerm := .app "senc" [m22, m2]
def m24 : GTerm := .app "senc" [(.pub "registration_accept"), m0]
def m25 : GTerm := .app "KDF" [(.fresh 146), (.fresh 12)]
def m26 : GTerm := .app "KDF" [m25, (.pub "MAX_NAS_COUNT")]
def m27 : GTerm := .app "KDF" [m25, m26]
def m28 : GTerm := .app "KDF" [m26, (.fresh 4)]
def m29 : GTerm := .app "pair" [(.fresh 53), (.fresh 109)]
def m30 : GTerm := .app "pair" [(.pub "0"), m29]
def m31 : GTerm := .app "pair" [m28, m30]
def m32 : GTerm := .app "pair" [(.fresh 4), m31]
def m33 : GTerm := .app "pair" [(.pub "ho_req"), m32]
def m34 : GTerm := .app "pair" [(.fresh 53), (.fresh 168)]
def m35 : GTerm := .app "pair" [(.pub "0"), m34]
def m36 : GTerm := .app "pair" [(.pub "ho_req_ack"), m35]
def m37 : GTerm := .app "pair" [(.pub "0"), (.fresh 168)]
def m38 : GTerm := .app "pair" [(.fresh 4), m37]
def m39 : GTerm := .app "pair" [(.pub "ho_init"), m38]
def m40 : GTerm := .app "senc" [m39, m26]
def m41 : GTerm := .app "senc" [(.pub "RRCReconfigurationComplete"), m28]
def m42 : GTerm := .app "pair" [(.pub "n2_path_switch_req"), (.fresh 109)]
def m43 : GTerm := .app "KDF" [m25, m27]
def m44 : GTerm := .app "pair" [m43, m19]
def m45 : GTerm := .app "pair" [(.pub "n2_path_switch_req_ack"), m44]
def m46 : GTerm := .app "senc" [m22, m28]
def m47 : GTerm := .app "senc" [(.pub "registration_accept"), m25]
def m48 : GTerm := .app "KDF" [m27, (.fresh 4)]
def m49 : GTerm := .app "pair" [m19, m29]
def m50 : GTerm := .app "pair" [m48, m49]
def m51 : GTerm := .app "pair" [(.fresh 4), m50]
def m52 : GTerm := .app "pair" [(.pub "ho_req"), m51]
def m53 : GTerm := .app "pair" [m19, m34]
def m54 : GTerm := .app "pair" [(.pub "ho_req_ack"), m53]
def m55 : GTerm := .app "pair" [m19, (.fresh 168)]
def m56 : GTerm := .app "pair" [(.fresh 4), m55]
def m57 : GTerm := .app "pair" [(.pub "ho_init"), m56]
def m58 : GTerm := .app "senc" [m57, m26]
def m59 : GTerm := .app "senc" [(.pub "RRCReconfigurationComplete"), m48]
def m60 : GTerm := .app "senc" [m22, m48]
def m61 : GTerm := .app "KDF" [(.fresh 261), (.fresh 12)]
def m62 : GTerm := .app "KDF" [m61, (.pub "MAX_NAS_COUNT")]
def m63 : GTerm := .app "KDF" [m61, m62]
def m64 : GTerm := .app "KDF" [m62, (.fresh 8)]
def m65 : GTerm := .app "pair" [(.fresh 168), (.fresh 224)]
def m66 : GTerm := .app "pair" [(.pub "0"), m65]
def m67 : GTerm := .app "pair" [m64, m66]
def m68 : GTerm := .app "pair" [(.fresh 8), m67]
def m69 : GTerm := .app "pair" [(.pub "ho_req"), m68]
def m70 : GTerm := .app "pair" [(.fresh 168), (.fresh 283)]
def m71 : GTerm := .app "pair" [(.pub "0"), m70]
def m72 : GTerm := .app "pair" [(.pub "ho_req_ack"), m71]
def m73 : GTerm := .app "pair" [(.pub "0"), (.fresh 283)]
def m74 : GTerm := .app "pair" [(.fresh 8), m73]
def m75 : GTerm := .app "pair" [(.pub "ho_init"), m74]
def m76 : GTerm := .app "senc" [m75, m62]
def m77 : GTerm := .app "senc" [(.pub "RRCReconfigurationComplete"), m64]
def m78 : GTerm := .app "pair" [(.pub "n2_path_switch_req"), (.fresh 224)]
def m79 : GTerm := .app "KDF" [m61, m63]
def m80 : GTerm := .app "pair" [m79, m19]
def m81 : GTerm := .app "pair" [(.pub "n2_path_switch_req_ack"), m80]
def m82 : GTerm := .app "senc" [m22, m64]
def m83 : GTerm := .app "senc" [(.pub "registration_accept"), m61]
def m84 : GTerm := .app "KDF" [m63, (.fresh 8)]
def m85 : GTerm := .app "pair" [m19, m65]
def m86 : GTerm := .app "pair" [m84, m85]
def m87 : GTerm := .app "pair" [(.fresh 8), m86]
def m88 : GTerm := .app "pair" [(.pub "ho_req"), m87]
def m89 : GTerm := .app "pair" [m19, m70]
def m90 : GTerm := .app "pair" [(.pub "ho_req_ack"), m89]
def m91 : GTerm := .app "pair" [m19, (.fresh 283)]
def m92 : GTerm := .app "pair" [(.fresh 8), m91]
def m93 : GTerm := .app "pair" [(.pub "ho_init"), m92]
def m94 : GTerm := .app "senc" [m93, m62]
def m95 : GTerm := .app "senc" [(.pub "RRCReconfigurationComplete"), m84]
def m96 : GTerm := .app "senc" [m22, m84]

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

def init_RAN (v0 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_RAN" 5 [
    (⟨"RAN_ID", .fresh⟩, v0)] hs

def create_UE (v0 v1 : GTerm) (hs : List Nat) : Step :=
  .applyRule "create_UE" 6 [
    (⟨"CN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1)] hs

def init_UE (v0 v1 v2 v3 v4 v5 v6 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_UE" 7 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"SUPI", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"C_RNTI", .fresh⟩, v4),
    (⟨"5G_GUTI", .fresh⟩, v5),
    (⟨"PDU_SESSION_ID", .fresh⟩, v6)] hs

def connect_networks_Xn (v0 v1 : GTerm) (hs : List Nat) : Step :=
  .applyRule "connect_networks_Xn" 8 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1)] hs

def connect_networks_N2_N3 (v0 v1 v2 v3 : GTerm) (hs : List Nat) : Step :=
  .applyRule "connect_networks_N2_N3" 9 [
    (⟨"RAN_ID", .fresh⟩, v0),
    (⟨"CN_ID", .fresh⟩, v1),
    (⟨"cid_N2", .fresh⟩, v2),
    (⟨"cid_N3", .fresh⟩, v3)] hs

def sran_snd_ho_req_hkd (v0 v1 v2 v3 v4 v5 v6 v7 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_snd_ho_req_hkd" 15 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"NH", .msg⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"PDU_SESSION_ID", .fresh⟩, v6),
    (⟨"cid_Xn", .fresh⟩, v7)] hs

def sran_snd_ho_req_vkd (v0 v1 v2 v3 v4 v5 v6 v7 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_snd_ho_req_vkd" 16 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"NH", .msg⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"PDU_SESSION_ID", .fresh⟩, v6),
    (⟨"cid_Xn", .fresh⟩, v7)] hs

def tran_rcv_ho_req_snd_ack (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_rcv_ho_req_snd_ack" 17 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"PDU_SESSION_ID", .fresh⟩, v2),
    (⟨"CN_ID", .fresh⟩, v3),
    (⟨"SUPI", .fresh⟩, v4),
    (⟨"cid_Xn", .fresh⟩, v5),
    (⟨"K_gNB_star", .msg⟩, v6),
    (⟨"NCC", .msg⟩, v7),
    (⟨"C_RNTI_current", .fresh⟩, v8),
    (⟨"C_RNTI_new", .fresh⟩, v9)] hs

def sran_rcv_ho_req_ack (v0 v1 v2 v3 v4 v5 v6 v7 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_rcv_ho_req_ack" 18 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"K_gNB_star", .msg⟩, v3),
    (⟨"C_RNTI", .fresh⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"cid_Xn", .fresh⟩, v6),
    (⟨"C_RNTI_new", .fresh⟩, v7)] hs

def sran_snd_ran_init_and_sn_status_transfer (v0 v1 v2 v3 v4 v5 v6 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_snd_ran_init_and_sn_status_transfer" 19 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"K_gNB_star", .msg⟩, v3),
    (⟨"C_RNTI_new", .fresh⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"cid_Xn", .fresh⟩, v6)] hs

def ue_rcv_ran_init_hkd (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_ran_init_hkd" 20 [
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
    (⟨"C_RNTI_new", .msg⟩, v11)] hs

def ue_rcv_ran_init_vkd (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_ran_init_vkd" 21 [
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
    (⟨"C_RNTI_new", .msg⟩, v11)] hs

def ue_snd_ran_completion (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_snd_ran_completion" 22 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SUPI", .fresh⟩, v2),
    (⟨"5G_GUTI", .fresh⟩, v3),
    (⟨"K_SEAF_initial", .fresh⟩, v4),
    (⟨"K_SEAF", .fresh⟩, v5),
    (⟨"K_AMF", .msg⟩, v6),
    (⟨"K_gNB_star", .msg⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9)] hs

def tran_rcv_sn_status_transfer_and_ran_completion (v0 v1 v2 v3 v4 v5 v6 v7 v8 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_rcv_sn_status_transfer_and_ran_completion" 23 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"PDU_SESSION_ID", .fresh⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"cid_Xn", .fresh⟩, v6),
    (⟨"CN_ID", .fresh⟩, v7),
    (⟨"SUPI", .fresh⟩, v8)] hs

def tran_snd_n2_path_switch_req (v0 v1 v2 v3 v4 v5 v6 v7 v8 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_snd_n2_path_switch_req" 24 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"PDU_SESSION_ID", .fresh⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"cid_Xn", .fresh⟩, v6),
    (⟨"cid_N2", .fresh⟩, v7),
    (⟨"CN_ID", .fresh⟩, v8)] hs

def cn_rcv_n2_path_switch_req_snd_n3_end_marker (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_n2_path_switch_req_snd_n3_end_marker" 25 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"PDU_SESSION_ID", .fresh⟩, v5),
    (⟨"NH", .msg⟩, v6),
    (⟨"NCC", .msg⟩, v7),
    (⟨"SUPI", .fresh⟩, v8),
    (⟨"cid_N2", .fresh⟩, v9),
    (⟨"cid_N3", .fresh⟩, v10)] hs

def sran_fwd_n3_end_marker (v0 v1 v2 v3 v4 v5 v6 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_fwd_n3_end_marker" 26 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"K_gNB_star", .msg⟩, v3),
    (⟨"cid_Xn", .fresh⟩, v4),
    (⟨"cid_N3", .fresh⟩, v5),
    (⟨"CN_ID", .fresh⟩, v6)] hs

def cn_snd_n2_path_switch_req_ack (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_snd_n2_path_switch_req_ack" 27 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"CN_ID", .fresh⟩, v2),
    (⟨"K_SEAF", .fresh⟩, v3),
    (⟨"K_AMF", .msg⟩, v4),
    (⟨"PDU_SESSION_ID", .fresh⟩, v5),
    (⟨"NH", .msg⟩, v6),
    (⟨"NCC", .msg⟩, v7),
    (⟨"cid_N2", .fresh⟩, v8),
    (⟨"SUPI", .fresh⟩, v9),
    (⟨"PDU_SESSION_ID_new", .fresh⟩, v10)] hs

def tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources" 28 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"NCC", .msg⟩, v4),
    (⟨"cid_Xn", .fresh⟩, v5),
    (⟨"cid_N2", .fresh⟩, v6),
    (⟨"CN_ID", .fresh⟩, v7),
    (⟨"NH_fresh", .msg⟩, v8),
    (⟨"NCC_inc", .msg⟩, v9)] hs

def sran_receve_release_resources (v0 v1 v2 v3 v4 : GTerm) (hs : List Nat) : Step :=
  .applyRule "sran_receve_release_resources" 29 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB", .msg⟩, v2),
    (⟨"K_gNB_star", .msg⟩, v3),
    (⟨"cid_Xn", .fresh⟩, v4)] hs

def ue_snd_registration_req (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_snd_registration_req" 30 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SUPI", .fresh⟩, v2),
    (⟨"5G_GUTI", .fresh⟩, v3),
    (⟨"K_SEAF_initial", .fresh⟩, v4),
    (⟨"K_SEAF", .fresh⟩, v5),
    (⟨"K_AMF", .msg⟩, v6),
    (⟨"K_gNB_star", .msg⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9)] hs

def tran_fwd_registration_req (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "tran_fwd_registration_req" 31 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"NH", .msg⟩, v4),
    (⟨"NCC", .msg⟩, v5),
    (⟨"cid_Xn", .fresh⟩, v6),
    (⟨"cid_N2", .fresh⟩, v7),
    (⟨"CN_ID", .fresh⟩, v8),
    (⟨"5G_GUTI", .msg⟩, v9)] hs

def cn_rcv_registration_req_registration_accept (v0 v1 v2 v3 v4 v5 v6 v7 v8 : GTerm) (hs : List Nat) : Step :=
  .applyRule "cn_rcv_registration_req_registration_accept" 32 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"CN_ID", .fresh⟩, v1),
    (⟨"K_SEAF", .fresh⟩, v2),
    (⟨"K_AMF", .msg⟩, v3),
    (⟨"PDU_SESSION_ID", .fresh⟩, v4),
    (⟨"NH", .msg⟩, v5),
    (⟨"NCC", .msg⟩, v6),
    (⟨"cid_N2", .fresh⟩, v7),
    (⟨"5G_GUTI", .msg⟩, v8)] hs

def ue_rcv_registration_accept (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GTerm) (hs : List Nat) : Step :=
  .applyRule "ue_rcv_registration_accept" 33 [
    (⟨"SRAN_ID", .fresh⟩, v0),
    (⟨"TRAN_ID", .fresh⟩, v1),
    (⟨"SUPI", .fresh⟩, v2),
    (⟨"5G_GUTI", .msg⟩, v3),
    (⟨"K_SEAF_initial", .fresh⟩, v4),
    (⟨"K_SEAF", .fresh⟩, v5),
    (⟨"K_AMF", .msg⟩, v6),
    (⟨"K_gNB_star", .msg⟩, v7),
    (⟨"NH", .msg⟩, v8),
    (⟨"NCC", .msg⟩, v9),
    (⟨"CN_ID", .fresh⟩, v10)] hs

def init_next_handover (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : GTerm) (hs : List Nat) : Step :=
  .applyRule "init_next_handover" 34 [
    (⟨"TRAN_ID", .fresh⟩, v0),
    (⟨"SRAN_ID", .fresh⟩, v1),
    (⟨"K_gNB_star", .msg⟩, v2),
    (⟨"C_RNTI", .fresh⟩, v3),
    (⟨"SUPI", .fresh⟩, v4),
    (⟨"5G_GUTI", .fresh⟩, v5),
    (⟨"K_SEAF_initial", .fresh⟩, v6),
    (⟨"CN_ID", .fresh⟩, v7),
    (⟨"PDU_SESSION_ID", .fresh⟩, v8),
    (⟨"K_SEAF", .fresh⟩, v9)] hs

end HandoverXnPlan
