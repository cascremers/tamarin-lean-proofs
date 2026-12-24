-- The replay of Tamarin's trace for lemma `executability` of `examples/wisec21-5G-handover/inter-5G/5GS_to_EPS_over_N26/5G_handover.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.ReplayModel

set_option tamarin.corpusLemmas true

namespace «5gs_to_eps_over_n26_handover».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "0" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "union" [.pub "1", .pub "1"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "union" [.pub "1", .pub "1"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"eNB_ID", .fresh⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"gNB_ID", .fresh⟩, .fresh 10)]
def i5 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"SUPI", .fresh⟩, .fresh 14)]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"MME_ID", .fresh⟩, .fresh 17)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"cid_S1", .fresh⟩, .fresh 21), (⟨"eNB_ID", .fresh⟩, .fresh 6)]
def i8 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [8, 19])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24)]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"K_AMF", .fresh⟩, .fresh 29), (⟨"SUPI", .fresh⟩, .fresh 14), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [26, 12, 8, 16, 1])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"cid_N2", .fresh⟩, .fresh 36), (⟨"gNB_ID", .fresh⟩, .fresh 10)]
def i11 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [12, 26])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"cid_N2", .fresh⟩, .fresh 36), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"K_gNB", .msg⟩, .app "KDF" [.fresh 29, .pub "MAX_NAS_COUNT"])]
def i12 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [34, 38])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 36), (⟨"A", .msg⟩, .fresh 10), (⟨"B", .msg⟩, .fresh 24), (⟨"m", .msg⟩, .app "pair" [.pub "ho_req", .app "pair" [.fresh 28, .fresh 6]])]
def i13 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [41])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 36), (⟨"A", .msg⟩, .fresh 10), (⟨"B", .msg⟩, .fresh 24), (⟨"m", .msg⟩, .app "pair" [.pub "ho_req", .app "pair" [.fresh 28, .fresh 6]])]
def i14 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [43])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"cid_N26", .fresh⟩, .fresh 46)]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [26, 19])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"K_AMF", .fresh⟩, .fresh 29), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"SUPI", .fresh⟩, .fresh 14), (⟨"cid_N2", .fresh⟩, .fresh 36), (⟨"cid_N26", .fresh⟩, .fresh 46), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"NAS_COUNT", .msg⟩, .pub "0")]
def i16 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [35, 38, 48, 45])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 46), (⟨"A", .msg⟩, .fresh 24), (⟨"B", .msg⟩, .fresh 17), (⟨"m", .msg⟩, .app "pair" [.pub "fr_req", .app "pair" [.app "KDF" [.fresh 29, .pub "0"], .app "pair" [.fresh 28, .app "pair" [.fresh 6, .app "pair" [.app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]], .app "union" [.pub "1", .pub "1"]]]]]])]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [54])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 46), (⟨"A", .msg⟩, .fresh 24), (⟨"B", .msg⟩, .fresh 17), (⟨"m", .msg⟩, .app "pair" [.pub "fr_req", .app "pair" [.app "KDF" [.fresh 29, .pub "0"], .app "pair" [.fresh 28, .app "pair" [.fresh 6, .app "pair" [.app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]], .app "union" [.pub "1", .pub "1"]]]]]])]
def i18 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [56])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"MME_UE_S1AP_ID", .fresh⟩, .fresh 59), (⟨"cid_N26", .fresh⟩, .fresh 46), (⟨"cid_S1", .fresh⟩, .fresh 21), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"K_ASME", .msg⟩, .app "KDF" [.fresh 29, .pub "0"]), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]])]
def i19 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [19, 48, 23, 58, 3])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 21), (⟨"A", .msg⟩, .fresh 17), (⟨"B", .msg⟩, .fresh 6), (⟨"m", .msg⟩, .app "pair" [.pub "s1_ho_req", .app "pair" [.fresh 59, .app "pair" [.app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]], .app "union" [.pub "1", .pub "1"]]]])]
def i20 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [62])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 21), (⟨"A", .msg⟩, .fresh 17), (⟨"B", .msg⟩, .fresh 6), (⟨"m", .msg⟩, .app "pair" [.pub "s1_ho_req", .app "pair" [.fresh 59, .app "pair" [.app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]], .app "union" [.pub "1", .pub "1"]]]])]
def i21 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [65])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"MME_UE_S1AP_ID", .fresh⟩, .fresh 59), (⟨"SUPI", .fresh⟩, .fresh 14), (⟨"cid_S1", .fresh⟩, .fresh 21), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 68), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]])]
def i22 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [8, 23, 51, 67, 5])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 21), (⟨"A", .msg⟩, .fresh 6), (⟨"B", .msg⟩, .fresh 17), (⟨"m", .msg⟩, .app "pair" [.pub "s1_ho_req_ack", .app "pair" [.fresh 59, .app "pair" [.fresh 68, .app "union" [.pub "1", .pub "1"]]]])]
def i23 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [72])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 21), (⟨"A", .msg⟩, .fresh 6), (⟨"B", .msg⟩, .fresh 17), (⟨"m", .msg⟩, .app "pair" [.pub "s1_ho_req_ack", .app "pair" [.fresh 59, .app "pair" [.fresh 68, .app "union" [.pub "1", .pub "1"]]]])]
def i24 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [75])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"MME_UE_S1AP_ID", .fresh⟩, .fresh 59), (⟨"cid_N26", .fresh⟩, .fresh 46), (⟨"cid_S1", .fresh⟩, .fresh 21), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 68), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"K_ASME", .msg⟩, .app "KDF" [.fresh 29, .pub "0"]), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]])]
def i25 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [61, 48, 23, 77])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 46), (⟨"A", .msg⟩, .fresh 17), (⟨"B", .msg⟩, .fresh 24), (⟨"m", .msg⟩, .app "pair" [.pub "ffr_res", .app "pair" [.fresh 28, .app "union" [.pub "1", .pub "1"]]])]
def i26 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [80])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 46), (⟨"A", .msg⟩, .fresh 17), (⟨"B", .msg⟩, .fresh 24), (⟨"m", .msg⟩, .app "pair" [.pub "ffr_res", .app "pair" [.fresh 28, .app "union" [.pub "1", .pub "1"]]])]
def i27 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [82])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"K_AMF", .fresh⟩, .fresh 29), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"SUPI", .fresh⟩, .fresh 14), (⟨"cid_N2", .fresh⟩, .fresh 36), (⟨"cid_N26", .fresh⟩, .fresh 46), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"K_ASME", .msg⟩, .app "KDF" [.fresh 29, .pub "0"]), (⟨"NAS_COUNT", .msg⟩, .pub "0"), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]])]
def i28 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [50, 38, 48, 84])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 36), (⟨"A", .msg⟩, .fresh 24), (⟨"B", .msg⟩, .fresh 10), (⟨"m", .msg⟩, .app "pair" [.pub "ho_cmd", .app "pair" [.fresh 28, .app "pair" [.app "union" [.pub "1", .pub "1"], .pub "0"]]])]
def i29 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [87])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 36), (⟨"A", .msg⟩, .fresh 24), (⟨"B", .msg⟩, .fresh 10), (⟨"m", .msg⟩, .app "pair" [.pub "ho_cmd", .app "pair" [.fresh 28, .app "pair" [.app "union" [.pub "1", .pub "1"], .pub "0"]]])]
def i30 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [89])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"cid_N2", .fresh⟩, .fresh 36), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"K_gNB", .msg⟩, .app "KDF" [.fresh 29, .pub "MAX_NAS_COUNT"]), (⟨"NAS_COUNT", .msg⟩, .pub "0"), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"])]
def i31 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [40, 38, 91])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "ho_cmd", .app "pair" [.fresh 6, .app "pair" [.app "union" [.pub "1", .pub "1"], .pub "0"]]], .app "KDF" [.fresh 29, .pub "MAX_NAS_COUNT"]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"K_AMF", .fresh⟩, .fresh 29), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"SUPI", .fresh⟩, .fresh 14), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"K_gNB", .msg⟩, .app "KDF" [.fresh 29, .pub "MAX_NAS_COUNT"]), (⟨"NAS_COUNT", .msg⟩, .pub "0"), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"])]
def i33 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [33, 51, 96])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.app "senc" [.pub "handover_complete", .app "KDF" [.app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]], .fresh 6]] : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"MME_UE_S1AP_ID", .fresh⟩, .fresh 59), (⟨"SUPI", .fresh⟩, .fresh 14), (⟨"cid_S1", .fresh⟩, .fresh 21), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"eNB_UE_S1AP_ID", .fresh⟩, .fresh 68), (⟨"gNB_ID", .fresh⟩, .fresh 10), (⟨"K_eNB_star", .msg⟩, .app "KDF" [.app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]], .fresh 6]), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]])]
def i35 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [70, 51, 23, 101])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 21), (⟨"A", .msg⟩, .fresh 6), (⟨"B", .msg⟩, .fresh 17), (⟨"m", .msg⟩, .pub "handover_notify")]
def i36 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [104])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 21), (⟨"A", .msg⟩, .fresh 6), (⟨"B", .msg⟩, .fresh 17), (⟨"m", .msg⟩, .pub "handover_notify")]
def i37 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [106])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"AMF_ID", .fresh⟩, .fresh 24), (⟨"MME_ID", .fresh⟩, .fresh 17), (⟨"MME_UE_S1AP_ID", .fresh⟩, .fresh 59), (⟨"cid_S1", .fresh⟩, .fresh 21), (⟨"eNB_ID", .fresh⟩, .fresh 6), (⟨"gNB_UE_ID", .fresh⟩, .fresh 28), (⟨"K_ASME", .msg⟩, .app "KDF" [.fresh 29, .pub "0"]), (⟨"NCC", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"NH", .msg⟩, .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .app "KDF" [.app "KDF" [.fresh 29, .pub "0"], .pub "MAX_NAS_COUNT"]]])]
def i38 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [79, 23, 108])⟩
def s38 : ExecTrace := runStep transition s37 i38

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "0") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "union" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "union" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».init_eNB.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».init_gNB.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».create_UE.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».init_MME.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».connect_networks_S1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».init_AMF.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».init_UE.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».connect_networks_N2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».gnb_snd_ho_req.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».connect_networks_N26.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».amf_rcv_ho_req_snd_fr_req.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».mme_rcv_fr_req_snd_s1_ho_req.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».enb_rcv_s1_ho_req_snd_ack.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».mme_rcv_ack_snd_fr_res.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».amf_rcv_fr_res_snd_ho_cmd.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».gnb_fwd_ho_cm.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.sent 94) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».ue_rcv_ho_cmd_snd_ho_complete.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.sent 99) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».enb_rcv_ho_complete_snd_ho_notify.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».send_secure.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».receive_secure.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig «5gs_to_eps_over_n26_handover».mme_rcv_ho_notify.deep bs38 (by native_decide) (by native_decide))

theorem reachable : s38.Reachable transition := r38

theorem linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s38).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s38 «5gs_to_eps_over_n26_handover».executability.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s38))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s38 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : «5gs_to_eps_over_n26_handover».executability := (semantics_iff «5gs_to_eps_over_n26_handover».executability.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s38, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s38) (by native_decide)⟩
end «5gs_to_eps_over_n26_handover».Replay
