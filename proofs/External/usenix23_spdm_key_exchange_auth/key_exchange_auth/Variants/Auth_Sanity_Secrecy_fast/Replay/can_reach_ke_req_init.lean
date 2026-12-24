-- The replay of Tamarin's trace for lemma `can_reach_ke_req_init` of `corpus-large/usenix23-spdm-key-exchange-auth/key_exchange_auth+Auth+Sanity+Secrecy+fast.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ReplayModel`. Regenerate instead of editing.
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "Auth,Sanity,Secrecy,fast"

namespace spdm_kex.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?version" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Version", .pub "?VR"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "?C" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "?v1", .pub "?v2"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "?a1", .pub "?a2"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.pub "?CR.1" : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "?v1.1", .pub "?v2.1"] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "?a1.1", .pub "?a2.1"] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .pub "?CR"]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 21), (⟨"oid", .fresh⟩, .fresh 20), (⟨"a1", .msg⟩, .pub "?a1"), (⟨"a2", .msg⟩, .pub "?a2"), (⟨"capabilities", .msg⟩, .pub "?C"), (⟨"v1", .msg⟩, .pub "?v1"), (⟨"v2", .msg⟩, .pub "?v2")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [5, 7, 9])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 27), (⟨"oid", .fresh⟩, .fresh 26), (⟨"a1", .msg⟩, .pub "?a1.1"), (⟨"a2", .msg⟩, .pub "?a2.1"), (⟨"capabilities", .msg⟩, .pub "?CR.1"), (⟨"v1", .msg⟩, .pub "?v1.1"), (⟨"v2", .msg⟩, .pub "?v2.1")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [11, 13, 15])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"AR", .msg⟩, .app "pair" [.pub "?a1.1", .pub "?a2.1"]), (⟨"C", .msg⟩, .pub "?C"), (⟨"CR", .msg⟩, .pub "?CR.1"), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VR", .msg⟩, .app "pair" [.pub "?v1.1", .pub "?v2.1"])]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [23, 29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Capabilities", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]]]]), (⟨"VR", .msg⟩, .pub "?VR"), (⟨"optionsTranscript", .msg⟩, .pub "NULL"), (⟨"trash1", .msg⟩, .pub "NULL"), (⟨"trash2", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?version")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [34, 3, 1])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"C", .msg⟩, .pub "?C"), (⟨"CR", .msg⟩, .pub "?CR"), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]), (⟨"optionsTranscript", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?version")]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [37, 19])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .app "pair" [.pub "?a1", .pub "?a2"]]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"optionsTranscript", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?version")]
def i16 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [40, 17])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 44)]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 49), (⟨"oid", .fresh⟩, .fresh 26), (⟨"rootkey", .fresh⟩, .fresh 44), (⟨"A", .msg⟩, .app "pair" [.pub "?a1.1", .pub "?a2.1"]), (⟨"C", .msg⟩, .pub "?CR.1"), (⟨"V", .msg⟩, .app "pair" [.pub "?v1.1", .pub "?v2.1"])]
def i18 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [29, 46])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.app "pk" [.fresh 49], .app "sign" [.app "pair" [.fresh 26, .app "pk" [.fresh 49]], .fresh 44]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"oidI", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"rootkey", .fresh⟩, .fresh 44), (⟨"sid", .fresh⟩, .fresh 57), (⟨"tidI", .fresh⟩, .fresh 32), (⟨"AI", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"CI", .msg⟩, .pub "?C"), (⟨"VCATranscriptI", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .app "pair" [.pub "?a1", .pub "?a2"]]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]]), (⟨"VI", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"axI", .msg⟩, .pub "?ax"), (⟨"digestR", .msg⟩, .pub "NULL"), (⟨"in_pkR", .msg⟩, .app "pk" [.fresh 49]), (⟨"optionsTranscriptI", .msg⟩, .pub "NULL"), (⟨"somePKR", .msg⟩, .pub "NULL"), (⟨"version", .msg⟩, .pub "?version")]
def i20 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [43, 56, 46])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"initSessionId", .fresh⟩, .fresh 63), (⟨"newPrivKey", .fresh⟩, .fresh 62), (⟨"nonce", .fresh⟩, .fresh 61), (⟨"oidI", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"sid", .fresh⟩, .fresh 57), (⟨"tid", .fresh⟩, .fresh 32), (⟨"VCATrancriptI", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .app "pair" [.pub "?a1", .pub "?a2"]]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]]), (⟨"digestR", .msg⟩, .app "h" [.app "sign" [.app "pair" [.fresh 26, .app "pk" [.fresh 49]], .fresh 44]]), (⟨"gke", .msg⟩, .pub "NULL"), (⟨"messageTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Finish", .pub "NULL"], .app "union" [.app "pair" [.pub "Finish_Rsp", .pub "NULL"], .app "pair" [.pub "Key_Exchange_Resp", .pub "NULL"]]]), (⟨"pkR", .msg⟩, .app "pk" [.fresh 49]), (⟨"version", .msg⟩, .pub "?version")]
def i21 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [60])⟩
def s21 : ExecTrace := runStep transition s20 i21

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?version") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Version", .pub "?VR"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "?C") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "?v1", .pub "?v2"]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "?a1", .pub "?a2"]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.pub "?CR.1") _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "?v1.1", .pub "?v2.1"]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "?a1.1", .pub "?a2.1"]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .pub "?CR"]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig spdm_kex.createDevice.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig spdm_kex.createDevice.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig spdm_kex.I_Version_FirstRequest.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig spdm_kex.I_Capabilities_Request.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig spdm_kex.I_Algorithms_Request.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig spdm_kex.I_Algorithms_ProcessResponse.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig spdm_kex.CreateRootCert.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig spdm_kex.A_getCertHonest.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.app "fst" [.sent 54], .app "snd" [.sent 54]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig spdm_kex.I_Spawn_new_PK_Session.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig spdm_kex.I_KE_Request.deep bs21 (by native_decide) (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear TamarinDyLean.DFact s21 := linear_of_nodup s21 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s21).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s21 spdm_kex.can_reach_ke_req_init.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s21))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s21 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : spdm_kex.can_reach_ke_req_init := (semantics_iff spdm_kex.can_reach_ke_req_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s21, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s21) (by native_decide)⟩
end spdm_kex.Replay
