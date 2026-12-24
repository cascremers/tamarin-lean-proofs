-- The replay of Tamarin's trace for lemma `can_reach_cert_resp` of `corpus-large/usenix23-spdm-device-attestation/device_attestation_corpus+Sanity+fast.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplayModel`. Regenerate instead of editing.
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "Sanity,fast"
set_option tamarin.namespaceSuffix "_device_attestation"

namespace initphase_device_attestation.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Version", .pub "1"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?C" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "?V" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.pub "?A" : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Digest", .pub "?vx"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Certificate", .pub "?vx"] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?CI"]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?AI"]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.pub "?ax" : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 19), (⟨"oid", .fresh⟩, .fresh 18), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V")]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [3, 5, 7])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 18), (⟨"tid", .fresh⟩, .fresh 24), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V")]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [21, 1])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 18), (⟨"tid", .fresh⟩, .fresh 24), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"CI", .msg⟩, .pub "?CI"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V"]]]]]), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx")]
def i12 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [26, 13])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 18), (⟨"tid", .fresh⟩, .fresh 24), (⟨"A", .msg⟩, .pub "?A"), (⟨"AI", .msg⟩, .pub "?AI"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V"]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx")]
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29, 15, 17])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 34)]
def i14 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 39), (⟨"oid", .fresh⟩, .fresh 18), (⟨"rootkey", .fresh⟩, .fresh 34), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V")]
def i15 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [21, 36])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 39), (⟨"oid", .fresh⟩, .fresh 18), (⟨"tid", .fresh⟩, .fresh 24), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?AI"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V"]]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"cert", .msg⟩, .app "sign" [.app "pair" [.fresh 18, .app "pk" [.fresh 39]], .fresh 34]), (⟨"dig", .msg⟩, .pub "NULL"), (⟨"getdig", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]), (⟨"somepkI", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i16 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [32, 43, 9])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 39), (⟨"oid", .fresh⟩, .fresh 18), (⟨"tid", .fresh⟩, .fresh 24), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?AI"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V"]]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"cert", .msg⟩, .app "sign" [.app "pair" [.fresh 18, .app "pk" [.fresh 39]], .fresh 34]), (⟨"getcert", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [.app "sign" [.app "pair" [.fresh 18, .app "pk" [.fresh 39]], .fresh 34]]]]], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]), (⟨"somepkI", .msg⟩, .pub "NULL"), (⟨"tcert", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i17 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [46, 11, 43])⟩
def s17 : ExecTrace := runStep transition s16 i17

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Get_Version", .pub "1"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?C") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "?V") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.pub "?A") _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "Get_Digest", .pub "?vx"]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "Get_Certificate", .pub "?vx"]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?CI"]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?AI"]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.pub "?ax") _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Version_FirstResponse.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Capabilities_Response.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Algorithms_Response.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig initphase_device_attestation.CreateRootCert.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig initphase_device_attestation.getCertHonest.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Digest_Response.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Certificate_Response.deep bs17 (by native_decide) (by native_decide))

theorem reachable : s17.Reachable transition := r17

theorem linear : Linear TamarinDyLean.DFact s17 := linear_of_nodup s17 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s17).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s17 initphase_device_attestation.can_reach_cert_resp.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s17))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s17 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : initphase_device_attestation.can_reach_cert_resp := (semantics_iff initphase_device_attestation.can_reach_cert_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s17, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s17) (by native_decide)⟩
end initphase_device_attestation.Replay
