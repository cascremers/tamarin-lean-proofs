import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Theory
import TamarinDyLean.Replay.Semantics

/- The requester accepts measurements signed using an attacker certificate. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

#tamarin_dylean composition_spdm_fix.deep as composition_spdm_fix.Replay
namespace composition_spdm_fix.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
private def msg0 : GTerm := .app "pair" [.pub "1", .pub "1"]
def i2 : transition.Input := ⟨.isend, (msg0 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (msg0 : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3

def bs4 : TamarinDyLean.Replay.Bindings :=
  [(⟨"measure", .fresh⟩, .fresh 7),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"a1", .msg⟩, .pub "1"),
  (⟨"a2", .msg⟩, .pub "1"),
  (⟨"capabilities", .msg⟩, .pub "1"),
  (⟨"v1", .msg⟩, .pub "1"),
  (⟨"v2", .msg⟩, .pub "1")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 3, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4

def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 12)]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.fresh 6 : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6

def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 19),
  (⟨"rootkey", .fresh⟩, .fresh 12),
  (⟨"oid", .msg⟩, .fresh 6)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [18, 14])⟩
def s7 : ExecTrace := runStep transition s6 i7

def bs8 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"AR", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"CR", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VR", .msg⟩, msg0)]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [9, 9])⟩
def s8 : ExecTrace := runStep transition s7 i8
private def msg1 : GTerm := .app "pair" [.pub "Version", .pub "1"]
def i9 : transition.Input := ⟨.isend, (msg1 : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
private def msg2 : GTerm := .app "pair" [.pub "Algorithms", .pub "NULL"]
private def msg3 : GTerm := .app "pair" [.pub "Capabilities", .pub "NULL"]
private def msg4 : GTerm := .app "pair" [.pub "Get_Version", .pub "1"]
private def msg5 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]
private def msg6 : GTerm := .app "pair" [.pub "Certificate", .pub "NULL"]
private def msg7 : GTerm := .app "pair" [.pub "Challenge", .pub "NULL"]
private def msg8 : GTerm := .app "pair" [.pub "Digest", .pub "NULL"]
private def msg9 : GTerm := .app "pair" [.pub "Get_Certificate", .pub "NULL"]
private def msg10 : GTerm := .app "pair" [.pub "Get_Challenge", .pub "NULL"]
private def msg11 : GTerm := .app "pair" [.pub "Get_Digest", .pub "NULL"]
private def msg12 : GTerm := .app "pair" [.pub "Get_Measurement", .pub "NULL"]
private def msg13 : GTerm := .app "pair" [.pub "Get_Version", msg4]
private def msg14 : GTerm := .app "union" [msg11, msg12]
private def msg15 : GTerm := .app "union" [msg13, msg5]
private def msg16 : GTerm := .app "union" [msg10, msg14]
private def msg17 : GTerm := .app "union" [msg3, msg15]
private def msg18 : GTerm := .app "union" [msg9, msg16]
private def msg19 : GTerm := .app "union" [msg2, msg17]
private def msg20 : GTerm := .app "union" [msg8, msg18]
private def msg21 : GTerm := .app "union" [msg7, msg20]
private def msg22 : GTerm := .app "union" [msg6, msg21]

def bs11 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg19),
  (⟨"VR", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"trash1", .msg⟩, .pub "NULL"),
  (⟨"trash2", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i11 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [25, 28, 30])⟩
def s11 : ExecTrace := runStep transition s10 i11
private def msg23 : GTerm := .app "pair" [.pub "Capabilities", msg0]
def i12 : transition.Input := ⟨.isend, (msg23 : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
private def msg24 : GTerm := .app "pair" [.pub "Get_Capabilities", msg0]
private def msg25 : GTerm := .app "pair" [.pub "Version", msg1]
private def msg26 : GTerm := .app "pair" [.pub "Get_Capabilities", msg24]
private def msg27 : GTerm := .app "union" [msg13, msg25]
private def msg28 : GTerm := .app "union" [msg26, msg27]
private def msg29 : GTerm := .app "union" [msg2, msg28]

def bs13 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"CR", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg29),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"vx", .msg⟩, .pub "1")]
def i13 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [32, 35])⟩
def s13 : ExecTrace := runStep transition s12 i13
private def msg30 : GTerm := .app "pair" [.pub "Algorithms", msg0]
def i14 : transition.Input := ⟨.isend, (msg30 : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
private def msg31 : GTerm := .app "pair" [.pub "1", msg0]
private def msg32 : GTerm := .app "pair" [.pub "Capabilities", msg23]
private def msg33 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg31]
private def msg34 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg33]
private def msg35 : GTerm := .app "union" [msg34, msg25]
private def msg36 : GTerm := .app "union" [msg13, msg35]
private def msg37 : GTerm := .app "union" [msg26, msg36]
private def msg38 : GTerm := .app "union" [msg32, msg37]

def bs15 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg38),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"vx", .msg⟩, .pub "1")]
def i15 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [37, 40])⟩
def s15 : ExecTrace := runStep transition s14 i15
private def msg39 : GTerm := .app "union" [msg10, msg12]
private def msg40 : GTerm := .app "pair" [.pub "Algorithms", msg30]
private def msg41 : GTerm := .app "union" [msg9, msg39]
private def msg42 : GTerm := .app "union" [msg8, msg41]
private def msg43 : GTerm := .app "union" [msg7, msg42]
private def msg44 : GTerm := .app "union" [msg6, msg43]
private def msg45 : GTerm := .app "union" [msg40, msg38]

def bs16 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg45),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, .pub "NULL"),
  (⟨"getdig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg44),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i16 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [42])⟩
def s16 : ExecTrace := runStep transition s15 i16
private def msg46 : GTerm := .app "pk" [.fresh 19]
private def msg47 : GTerm := .app "pair" [.fresh 6, msg46]
private def msg48 : GTerm := .app "sign" [msg47, .fresh 12]
private def msg49 : GTerm := .app "h" [msg48]
private def msg50 : GTerm := .app "pair" [.pub "1", msg49]
private def msg51 : GTerm := .app "pair" [.pub "Digest", msg50]
def i17 : transition.Input := ⟨.isend, (msg51 : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
private def msg52 : GTerm := .app "pair" [.pub "Get_Digest", .pub "1"]
private def msg53 : GTerm := .app "pair" [.pub "Get_Digest", msg52]
private def msg54 : GTerm := .app "union" [msg53, msg12]
private def msg55 : GTerm := .app "union" [msg10, msg54]
private def msg56 : GTerm := .app "union" [msg9, msg55]
private def msg57 : GTerm := .app "union" [msg7, msg56]
private def msg58 : GTerm := .app "union" [msg6, msg57]

def bs18 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg45),
  (⟨"anyDigest", .msg⟩, .pub "NULL"),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"dig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg58),
  (⟨"somecert", .msg⟩, msg48),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i18 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [44, 47])⟩
def s18 : ExecTrace := runStep transition s17 i18
private def msg59 : GTerm := .app "pair" [.pub "Digest", msg51]
private def msg60 : GTerm := .app "union" [msg59, msg55]
private def msg61 : GTerm := .app "union" [msg7, msg60]
private def msg62 : GTerm := .app "union" [msg6, msg61]

def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg45),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg49),
  (⟨"getcert", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg62),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i19 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [49])⟩
def s19 : ExecTrace := runStep transition s18 i19
private def msg63 : GTerm := .app "pair" [.pub "1", msg48]
private def msg64 : GTerm := .app "pair" [.pub "Certificate", msg63]
def i20 : transition.Input := ⟨.isend, (msg64 : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
private def msg65 : GTerm := .app "pair" [.pub "Get_Certificate", .pub "1"]
private def msg66 : GTerm := .app "pair" [.pub "Get_Certificate", msg65]
private def msg67 : GTerm := .app "union" [msg66, msg55]
private def msg68 : GTerm := .app "union" [msg59, msg67]
private def msg69 : GTerm := .app "union" [msg7, msg68]

def bs21 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 19),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"rootkey", .fresh⟩, .fresh 12),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg45),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg49),
  (⟨"optionsTranscript", .msg⟩, msg69),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"tcert", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i21 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [51, 14, 54])⟩
def s21 : ExecTrace := runStep transition s20 i21
private def msg70 : GTerm := .app "union" [msg10, msg53]
private def msg71 : GTerm := .app "union" [msg66, msg70]
private def msg72 : GTerm := .app "pair" [.pub "Certificate", msg64]
private def msg73 : GTerm := .app "union" [msg59, msg71]
private def msg74 : GTerm := .app "union" [msg7, msg73]
private def msg75 : GTerm := .app "union" [msg72, msg74]

def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"nonce", .fresh⟩, .fresh 57),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg45),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg49),
  (⟨"optionsTranscript", .msg⟩, msg75),
  (⟨"somepkR", .msg⟩, msg46),
  (⟨"vx", .msg⟩, .pub "1")]
def i22 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [56])⟩
def s22 : ExecTrace := runStep transition s21 i22
private def msg76 : GTerm := .app "pair" [.pub "1", .fresh 57]
private def msg77 : GTerm := .app "pair" [.pub "1", .pub "NULL"]
private def msg78 : GTerm := .app "pair" [.pub "Get_Measurement", msg76]
private def msg79 : GTerm := .app "pair" [.pub "1", msg77]
private def msg80 : GTerm := .app "pair" [.pub "Get_Measurement", msg78]
private def msg81 : GTerm := .app "pair" [.pub "1", msg79]
private def msg82 : GTerm := .app "pair" [.pub "Measurement", msg81]
private def msg83 : GTerm := .app "pair" [.pub "Measurement", msg82]
private def msg84 : GTerm := .app "union" [msg80, msg83]
private def msg85 : GTerm := .app "pair" [msg45, msg84]
private def msg86 : GTerm := .app "pair" [.pub "Measurement_Signing", msg85]
private def msg87 : GTerm := .app "pair" [.pub "1", msg86]
private def msg88 : GTerm := .app "h" [msg87]
private def msg89 : GTerm := .app "sign" [msg88, .fresh 19]
private def msg90 : GTerm := .app "pair" [.pub "1", msg89]
private def msg91 : GTerm := .app "pair" [.pub "1", msg90]
private def msg92 : GTerm := .app "pair" [.pub "1", msg91]
private def msg93 : GTerm := .app "pair" [.pub "Measurement", msg92]
def i23 : transition.Input := ⟨.isend, (msg93 : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23

def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltkR", .fresh⟩, .fresh 19),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 23),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"L1_transcript", .msg⟩, msg87),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg45),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg49),
  (⟨"measTrancript", .msg⟩, msg78),
  (⟨"measure_R", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg75),
  (⟨"respNonce", .msg⟩, .pub "1"),
  (⟨"somepkR", .msg⟩, msg46),
  (⟨"vx", .msg⟩, .pub "1")]
def i24 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [59, 62])⟩
def s24 : ExecTrace := runStep transition s23 i24

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig composition_spdm_fix.createDevice.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig composition_spdm_fix.CreateRootCert.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 11) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig composition_spdm_fix.getCertAttacker.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Version_FirstRequest.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "Version", .pub "1"]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.pub "1") _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Capabilities_Request.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "Capabilities", .app "pair" [.pub "1", .pub "1"]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Algorithms_Request.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "Algorithms", .app "pair" [.pub "1", .pub "1"]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Algorithms_ProcessResponse.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Digest_Request.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "Digest", .app "pair" [.pub "1", .app "h" [.app "snd" [.app "snd" [.sent 22]]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Digest_ReceiveUnknownDigest.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Certificate_Request.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "pair" [.pub "Certificate", .app "pair" [.pub "1", .app "snd" [.app "snd" [.sent 22]]]]) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Certificate_ProcessAndVerify.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Measurement_Request.deep bs22 (by native_decide) (by native_decide))
private def recipe0 : Deriv := .app "fst" [.sent 33]
private def recipe1 : Deriv := .app "fst" [.sent 38]
private def recipe2 : Deriv := .app "fst" [.sent 26]
private def recipe3 : Deriv := .app "snd" [.sent 33]
private def recipe4 : Deriv := .app "snd" [.sent 26]
private def recipe5 : Deriv := .app "pair" [.pub "Get_Measurement", .sent 60]
private def recipe6 : Deriv := .app "pair" [.pub "1", .pub "NULL"]
private def recipe7 : Deriv := .app "fst" [.sent 22]
private def recipe8 : Deriv := .app "pair" [recipe0, .sent 33]
private def recipe9 : Deriv := .app "pair" [recipe1, .sent 38]
private def recipe10 : Deriv := .app "pair" [recipe2, .sent 26]
private def recipe11 : Deriv := .app "pair" [.pub "Algorithms", recipe3]
private def recipe12 : Deriv := .app "pair" [.pub "Capabilities", recipe3]
private def recipe13 : Deriv := .app "pair" [.pub "Version", recipe4]
private def recipe14 : Deriv := .app "pair" [.pub "1", recipe6]
private def recipe15 : Deriv := .app "pair" [.pub "Algorithms", recipe11]
private def recipe16 : Deriv := .app "pair" [.pub "Capabilities", recipe12]
private def recipe17 : Deriv := .app "pair" [.pub "Version", recipe13]
private def recipe18 : Deriv := .app "pair" [.pub "1", recipe14]
private def recipe19 : Deriv := .app "union" [recipe16, recipe17]
private def recipe20 : Deriv := .app "pair" [.pub "Measurement", recipe18]
private def recipe21 : Deriv := .app "union" [recipe15, recipe19]
private def recipe22 : Deriv := .app "pair" [.pub "Measurement", recipe20]
private def recipe23 : Deriv := .app "union" [recipe10, recipe21]
private def recipe24 : Deriv := .app "union" [recipe5, recipe22]
private def recipe25 : Deriv := .app "union" [recipe9, recipe23]
private def recipe26 : Deriv := .app "union" [recipe8, recipe25]
private def recipe27 : Deriv := .app "pair" [recipe26, recipe24]
private def recipe28 : Deriv := .app "pair" [.pub "Measurement_Signing", recipe27]
private def recipe29 : Deriv := .app "pair" [.pub "1", recipe28]
private def recipe30 : Deriv := .app "h" [recipe29]
private def recipe31 : Deriv := .app "sign" [recipe30, recipe7]
private def recipe32 : Deriv := .app "pair" [.pub "1", recipe31]
private def recipe33 : Deriv := .app "pair" [.pub "1", recipe32]
private def recipe34 : Deriv := .app "pair" [.pub "1", recipe33]
private def recipe35 : Deriv := .app "pair" [.pub "Measurement", recipe34]
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (recipe35) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig composition_spdm_fix.I_Measurement_ProcessAndVerify.deep bs24 (by native_decide) (by native_decide))
#tamarin_model_correspondence

namespace At24
theorem reachable : s24.Reachable transition := r24
theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem MeasurementSanityCheck.proof : composition_spdm_fix.MeasurementSanityCheck :=
  (semantics_iff composition_spdm_fix.MeasurementSanityCheck.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s24, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s24) (by native_decide)⟩
end At24
end composition_spdm_fix.Replay
