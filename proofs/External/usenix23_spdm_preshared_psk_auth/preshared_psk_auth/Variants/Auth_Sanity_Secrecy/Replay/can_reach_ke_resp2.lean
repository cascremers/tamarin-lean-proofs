-- The replay of Tamarin's trace for lemma `can_reach_ke_resp2` of `corpus-large/usenix23-spdm-preshared-psk-auth/preshared_psk_auth+Auth+Sanity+Secrecy.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.ReplayModel`. Regenerate instead of editing.
import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "Auth,Sanity,Secrecy"
set_option tamarin.namespaceSuffix "_auth"

namespace spdm_psk_auth.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Version", .pub "1"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "?v1", .pub "?v2"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "?a1", .pub "?a2"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "?v1.1", .pub "?v2.1"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "?a1.1", .pub "?a2.1"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "union" [.pub "?C1", .pub "PSK"] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "union" [.pub "?C2", .pub "PSK"] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?CI"]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .pub "?AI"]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.pub "?ax" : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.pub "?initSessionId", .pub "?initNonce"]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 23), (⟨"oid", .fresh⟩, .fresh 22), (⟨"a1", .msg⟩, .pub "?a1"), (⟨"a2", .msg⟩, .pub "?a2"), (⟨"capabilities", .msg⟩, .app "union" [.pub "?C2", .pub "PSK"]), (⟨"v1", .msg⟩, .pub "?v1"), (⟨"v2", .msg⟩, .pub "?v2")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [13, 3, 5])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 29), (⟨"oid", .fresh⟩, .fresh 28), (⟨"a1", .msg⟩, .pub "?a1.1"), (⟨"a2", .msg⟩, .pub "?a2.1"), (⟨"capabilities", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]), (⟨"v1", .msg⟩, .pub "?v1.1"), (⟨"v2", .msg⟩, .pub "?v2.1")]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [11, 7, 9])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 22), (⟨"oidI", .fresh⟩, .fresh 28), (⟨"tid", .fresh⟩, .fresh 34), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"AI", .msg⟩, .app "pair" [.pub "?a1.1", .pub "?a2.1"]), (⟨"C", .msg⟩, .app "union" [.pub "?C2", .pub "PSK"]), (⟨"CI", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VI", .msg⟩, .app "pair" [.pub "?v1.1", .pub "?v2.1"])]
def i14 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [25, 31, 1])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 22), (⟨"oidI", .fresh⟩, .fresh 28), (⟨"tid", .fresh⟩, .fresh 34), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"C", .msg⟩, .app "union" [.pub "?C2", .pub "PSK"]), (⟨"CI", .msg⟩, .pub "?CI"), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]), (⟨"optionsTranscript", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?version")]
def i15 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [36, 15])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 22), (⟨"oidI", .fresh⟩, .fresh 28), (⟨"tid", .fresh⟩, .fresh 34), (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"AI", .msg⟩, .pub "?AI"), (⟨"C", .msg⟩, .app "union" [.pub "?C2", .pub "PSK"]), (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C2", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"optionsTranscript", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?version")]
def i16 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [39, 17, 19])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"oidI", .fresh⟩, .fresh 28), (⟨"oidR", .fresh⟩, .fresh 22), (⟨"sid", .fresh⟩, .fresh 44), (⟨"tidR", .fresh⟩, .fresh 34), (⟨"AR", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"CR", .msg⟩, .app "union" [.pub "?C2", .pub "PSK"]), (⟨"VCATranscriptR", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C2", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .pub "?AI"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]]]), (⟨"VR", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]), (⟨"axR", .msg⟩, .pub "?ax"), (⟨"digestI", .msg⟩, .pub "NULL"), (⟨"optionsTranscriptR", .msg⟩, .pub "NULL"), (⟨"pubKI", .msg⟩, .pub "NULL"), (⟨"version", .msg⟩, .pub "?version")]
def i17 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [42])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"key", .fresh⟩, .fresh 48), (⟨"oid1", .fresh⟩, .fresh 28), (⟨"oid2", .fresh⟩, .fresh 22), (⟨"A1", .msg⟩, .app "pair" [.pub "?a1.1", .pub "?a2.1"]), (⟨"A2", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]), (⟨"C1", .msg⟩, .pub "?C1"), (⟨"C2", .msg⟩, .pub "?C2"), (⟨"V1", .msg⟩, .app "pair" [.pub "?v1.1", .pub "?v2.1"]), (⟨"V2", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"])]
def i18 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [31, 25])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"key", .fresh⟩, .fresh 48), (⟨"oidI", .fresh⟩, .fresh 28), (⟨"oidR", .fresh⟩, .fresh 22), (⟨"respNonce", .fresh⟩, .fresh 51), (⟨"respSessionId", .fresh⟩, .fresh 52), (⟨"sid", .fresh⟩, .fresh 44), (⟨"tidR", .fresh⟩, .fresh 34), (⟨"VCATrancript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C2", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .pub "?AI"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]]]), (⟨"gke", .msg⟩, .pub "NULL"), (⟨"initNonce", .msg⟩, .pub "?initNonce"), (⟨"initSessionId", .msg⟩, .pub "?initSessionId"), (⟨"ker", .msg⟩, .pub "NULL"), (⟨"messageTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Finish", .pub "NULL"], .app "pair" [.pub "Finish_Rsp", .pub "NULL"]]), (⟨"somedigestI", .msg⟩, .pub "NULL"), (⟨"somepkI", .msg⟩, .pub "NULL"), (⟨"version", .msg⟩, .pub "?version")]
def i19 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [47, 50, 21])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Get_Version", .pub "1"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "?v1", .pub "?v2"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "?a1", .pub "?a2"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "?v1.1", .pub "?v2.1"]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "?a1.1", .pub "?a2.1"]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "union" [.pub "?C1", .pub "PSK"]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "union" [.pub "?C2", .pub "PSK"]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .pub "?CI"]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .pub "?AI"]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.pub "?ax") _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.pub "?initSessionId", .pub "?initNonce"]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig spdm_psk_auth.createDevice.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig spdm_psk_auth.createDevice.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig spdm_psk_auth.R_Version_FirstResponse.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig spdm_psk_auth.R_Capabilities_Response.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig spdm_psk_auth.R_Algorithms_Response.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig spdm_psk_auth.R_Spawn_new_PK_Session.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig spdm_psk_auth.sharePSK.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig spdm_psk_auth.R_PSK_Response_withNonce.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 spdm_psk_auth.can_reach_ke_resp2.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : spdm_psk_auth.can_reach_ke_resp2 := (semantics_iff spdm_psk_auth.can_reach_ke_resp2.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s19, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s19) (by native_decide)⟩
end spdm_psk_auth.Replay
