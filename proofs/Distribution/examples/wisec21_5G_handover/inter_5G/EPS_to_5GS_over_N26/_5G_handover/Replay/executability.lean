-- The replay of Tamarin's trace for lemma `executability` of `examples/wisec21-5G-handover/inter-5G/EPS_to_5GS_over_N26/5G_handover.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.ReplayModel

set_option tamarin.corpusLemmas true

namespace eps_to_5gs_over_n26_handover.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "0" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "0" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"eNB_ID", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"SUPI", .fresh⟩, .fresh 8)]
def i4 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"gNB_ID", .fresh⟩, .fresh 15)]
def i6 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"cid_N2", .fresh⟩, .fresh 19), (⟨"gNB_ID", .fresh⟩, .fresh 15)]
def i7 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [17, 13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"MME_ID", .fresh⟩, .fresh 22)]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"cid_N26", .fresh⟩, .fresh 26)]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [13, 24])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [13, 24, 6, 17, 10, 3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"cid_S1", .fresh⟩, .fresh 38), (⟨"eNB_ID", .fresh⟩, .fresh 4)]
def i11 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [6, 24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"cid_S1", .fresh⟩, .fresh 38), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"K_eNB", .msg⟩, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"])]
def i12 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [36, 40])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 38), (⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 22), (⟨"m", .msg⟩, .app "pair" [.pub "ho_required", .app "pair" [.fresh 29, .fresh 15]])]
def i13 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [43])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 38), (⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 22), (⟨"m", .msg⟩, .app "pair" [.pub "ho_required", .app "pair" [.fresh 29, .fresh 15]])]
def i14 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [45])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"cid_N26", .fresh⟩, .fresh 26), (⟨"cid_S1", .fresh⟩, .fresh 38), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"NAS_COUNT", .msg⟩, .pub "0"), (⟨"NCC", .msg⟩, .pub "0"), (⟨"NH", .msg⟩, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]])]
def i15 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [37, 40, 28, 47])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 26), (⟨"A", .msg⟩, .fresh 22), (⟨"B", .msg⟩, .fresh 11), (⟨"m", .msg⟩, .app "pair" [.pub "fr_req", .app "pair" [.fresh 30, .app "pair" [.fresh 29, .app "pair" [.fresh 15, .app "pair" [.pub "0", .app "pair" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]], .pub "0"]]]]]])]
def i16 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [51])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 26), (⟨"A", .msg⟩, .fresh 22), (⟨"B", .msg⟩, .fresh 11), (⟨"m", .msg⟩, .app "pair" [.pub "fr_req", .app "pair" [.fresh 30, .app "pair" [.fresh 29, .app "pair" [.fresh 15, .app "pair" [.pub "0", .app "pair" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]], .pub "0"]]]]]])]
def i17 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [53])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"AMF_UE_NGAP_ID", .fresh⟩, .fresh 56), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"cid_N2", .fresh⟩, .fresh 19), (⟨"cid_N26", .fresh⟩, .fresh 26), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"NAS_COUNT", .msg⟩, .pub "0"), (⟨"NCC", .msg⟩, .pub "0"), (⟨"NH", .msg⟩, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]])]
def i18 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [13, 28, 21, 50, 55])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 19), (⟨"A", .msg⟩, .fresh 11), (⟨"B", .msg⟩, .fresh 15), (⟨"m", .msg⟩, .app "pair" [.pub "ho_req", .app "pair" [.fresh 56, .app "pair" [.app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"], .pub "0"]]])]
def i19 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [61])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 19), (⟨"A", .msg⟩, .fresh 11), (⟨"B", .msg⟩, .fresh 15), (⟨"m", .msg⟩, .app "pair" [.pub "ho_req", .app "pair" [.fresh 56, .app "pair" [.app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"], .pub "0"]]])]
def i20 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [64])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"AMF_UE_NGAP_ID", .fresh⟩, .fresh 56), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"cid_N2", .fresh⟩, .fresh 19), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"gNB_UE_ID", .fresh⟩, .fresh 67), (⟨"NCC", .msg⟩, .pub "0"), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"])]
def i21 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [17, 21, 50, 66, 1])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 19), (⟨"A", .msg⟩, .fresh 15), (⟨"B", .msg⟩, .fresh 11), (⟨"m", .msg⟩, .app "pair" [.pub "ho_req_ack", .app "pair" [.fresh 56, .app "pair" [.fresh 67, .pub "0"]]])]
def i22 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [71])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 19), (⟨"A", .msg⟩, .fresh 15), (⟨"B", .msg⟩, .fresh 11), (⟨"m", .msg⟩, .app "pair" [.pub "ho_req_ack", .app "pair" [.fresh 56, .app "pair" [.fresh 67, .pub "0"]]])]
def i23 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [74])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"AMF_UE_NGAP_ID", .fresh⟩, .fresh 56), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"cid_N2", .fresh⟩, .fresh 19), (⟨"cid_N26", .fresh⟩, .fresh 26), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"gNB_UE_ID", .fresh⟩, .fresh 67), (⟨"K_AMF", .msg⟩, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]]), (⟨"NCC_new", .msg⟩, .pub "1"), (⟨"NH_new", .msg⟩, .app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"]])]
def i24 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [58, 21, 28, 76])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 26), (⟨"A", .msg⟩, .fresh 11), (⟨"B", .msg⟩, .fresh 22), (⟨"m", .msg⟩, .app "pair" [.pub "fr_res", .fresh 29])]
def i25 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [79])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 26), (⟨"A", .msg⟩, .fresh 11), (⟨"B", .msg⟩, .fresh 22), (⟨"m", .msg⟩, .app "pair" [.pub "fr_res", .fresh 29])]
def i26 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [81])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"cid_N26", .fresh⟩, .fresh 26), (⟨"cid_S1", .fresh⟩, .fresh 38), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"NAS_COUNT", .msg⟩, .pub "0"), (⟨"NCC", .msg⟩, .pub "0"), (⟨"NH", .msg⟩, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]])]
def i27 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [49, 28, 40, 83])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 38), (⟨"A", .msg⟩, .fresh 22), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "ho_cmd", .fresh 29])]
def i28 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [86])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 38), (⟨"A", .msg⟩, .fresh 22), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "ho_cmd", .fresh 29])]
def i29 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [88])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"cid_S1", .fresh⟩, .fresh 38), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"K_eNB", .msg⟩, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"])]
def i30 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [42, 40, 90])⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "ho_cmd", .fresh 15], .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]] : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"K_eNB", .msg⟩, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]), (⟨"NH", .msg⟩, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]])]
def i32 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [35, 50, 95])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "senc" [.pub "handover_complete", .app "KDF" [.app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"], .fresh 15]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"AMF_UE_NGAP_ID", .fresh⟩, .fresh 56), (⟨"MME_ID", .fresh⟩, .fresh 22), (⟨"SUPI", .fresh⟩, .fresh 8), (⟨"cid_N2", .fresh⟩, .fresh 19), (⟨"eNB_ID", .fresh⟩, .fresh 4), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"gNB_UE_ID", .fresh⟩, .fresh 67), (⟨"K_gNB_star", .msg⟩, .app "KDF" [.app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"], .fresh 15]), (⟨"NCC", .msg⟩, .pub "0"), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"])]
def i34 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [69, 21, 50, 100])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 19), (⟨"A", .msg⟩, .fresh 15), (⟨"B", .msg⟩, .fresh 11), (⟨"m", .msg⟩, .pub "handover_notify")]
def i35 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [103])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 19), (⟨"A", .msg⟩, .fresh 15), (⟨"B", .msg⟩, .fresh 11), (⟨"m", .msg⟩, .pub "handover_notify")]
def i36 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [105])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 11), (⟨"AMF_UE_NGAP_ID", .fresh⟩, .fresh 56), (⟨"K_ASME", .fresh⟩, .fresh 30), (⟨"cid_N2", .fresh⟩, .fresh 19), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 29), (⟨"gNB_ID", .fresh⟩, .fresh 15), (⟨"K_AMF", .msg⟩, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]]), (⟨"NCC_new", .msg⟩, .pub "1"), (⟨"NH_new", .msg⟩, .app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .app "KDF" [.app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .app "KDF" [.fresh 30, .pub "MAX_NAS_COUNT"]]]], .pub "MAX_NAS_COUNT"]])]
def i37 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [78, 21, 107])⟩
def s37 : ExecTrace := runStep transition s36 i37

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "0") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "0") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.init_eNB.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.create_UE.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.init_AMF.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.init_gNB.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.connect_networks_N2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.init_MME.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.connect_networks_N26.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.init_UE.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.connect_networks_S1.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.enb_snd_ho_required.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.mme_rcv_ho_req_snd_fr_req.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.amf_rcv_fr_req_snd_ho_req.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.gnb_rcv_ho_req_snd_ack.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.amf_rcv_ack_snd_fr_res.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.mme_rcv_fr_res_snd_ho_cmd.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.enb_fwd_ho_cmd.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.sent 93) _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.ue_rcv_ho_cmd_snd_ho_complete.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.sent 98) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.gnb_rcv_ho_complete_snd_ho_notify.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.send_secure.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.receive_secure.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig eps_to_5gs_over_n26_handover.amf_rcv_ho_notify.deep bs37 (by native_decide) (by native_decide))

theorem reachable : s37.Reachable transition := r37

theorem linear : Linear TamarinDyLean.DFact s37 := linear_of_nodup s37 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s37).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s37 eps_to_5gs_over_n26_handover.executability.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s37))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s37 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : eps_to_5gs_over_n26_handover.executability := (semantics_iff eps_to_5gs_over_n26_handover.executability.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s37, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s37) (by native_decide)⟩
end eps_to_5gs_over_n26_handover.Replay
