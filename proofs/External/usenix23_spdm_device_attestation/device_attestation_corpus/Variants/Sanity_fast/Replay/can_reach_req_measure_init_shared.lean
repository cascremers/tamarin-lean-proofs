-- The replay of Tamarin's trace for lemma `can_reach_req_measure_init_shared` of `corpus-large/usenix23-spdm-device-attestation/device_attestation_corpus+Sanity+fast.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplayModel`. Regenerate instead of editing.
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "Sanity,fast"
set_option tamarin.namespaceSuffix "_device_attestation"

namespace initphase_device_attestation.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?C" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?V" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "?A" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.pub "?CR.1" : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.pub "?VR.1" : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.pub "?AR" : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.pub "?vx" : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "Version", .pub "?VR"] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 21), (⟨"oid", .fresh⟩, .fresh 20), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [1, 3, 5])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 27), (⟨"oid", .fresh⟩, .fresh 26), (⟨"A", .msg⟩, .pub "?AR"), (⟨"C", .msg⟩, .pub "?CR.1"), (⟨"V", .msg⟩, .pub "?VR.1")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [7, 9, 11])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .pub "?A"), (⟨"AR", .msg⟩, .pub "?AR"), (⟨"C", .msg⟩, .pub "?C"), (⟨"CR", .msg⟩, .pub "?CR.1"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VR", .msg⟩, .pub "?VR.1")]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [23, 29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Capabilities", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]]]]), (⟨"VR", .msg⟩, .pub "?VR"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"trash1", .msg⟩, .pub "NULL"), (⟨"trash2", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [34, 19, 13])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"CR", .msg⟩, .pub "?CR"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx")]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [37, 17])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx")]
def i16 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [40, 15])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"nonce", .fresh⟩, .fresh 44), (⟨"oid", .fresh⟩, .fresh 20), (⟨"oidR", .fresh⟩, .fresh 26), (⟨"tid", .fresh⟩, .fresh 32), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"digest", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "pair" [.pub "Get_Digest", .pub "NULL"]]]]]]), (⟨"somepkR", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i17 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [43])⟩
def s17 : ExecTrace := runStep transition s16 i17

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?C") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?V") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "?A") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.pub "?CR.1") _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.pub "?VR.1") _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.pub "?AR") _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.pub "?vx") _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "Version", .pub "?VR"]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Version_FirstRequest.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Capabilities_Request.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Algorithms_Request.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Algorithms_ProcessResponse.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_MeasurementSharedPK_Request.deep bs17 (by native_decide) (by native_decide))

theorem reachable : s17.Reachable transition := r17

theorem linear : Linear TamarinDyLean.DFact s17 := linear_of_nodup s17 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s17).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s17 initphase_device_attestation.can_reach_req_measure_init_shared.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s17))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s17 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : initphase_device_attestation.can_reach_req_measure_init_shared := (semantics_iff initphase_device_attestation.can_reach_req_measure_init_shared.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s17, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s17) (by native_decide)⟩
end initphase_device_attestation.Replay
