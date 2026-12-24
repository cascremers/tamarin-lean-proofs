import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.ReplaySetup

/- Adapt the initiator replay through R_FinishPSK_Response. The devices
advertise the same capabilities, versions and algorithms. The responder can
therefore use either ordering of the two devices sharing the PSK. -/
namespace spdm_psk_refl.Replay.Handshake
open DY Tamarin

def messageTranscript29 : GTerm := .app "union" [.app "pair" [.pub "Finish", .pub "NULL"], .app "pair" [.pub "Finish_Rsp", .pub "NULL"]]
def messageTranscript24 : GTerm := .app "union" [.app "pair" [.pub "Finish", .pub "NULL"], .app "union" [.app "pair" [.pub "Finish_Rsp", .pub "NULL"], .app "pair" [.pub "Key_Exchange_Resp", .pub "NULL"]]]
def messageTranscript31 : GTerm := .app "union" [.app "pair" [.pub "Finish_Rsp", .pub "NULL"], .app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.fresh 64, .fresh 63]]]]]
def VCATranscript20 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Capabilities", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]]]]
def VCATranscript18 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]
def VCATranscript21 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]
def VCATranscript27 : GTerm := .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]
def VCATranscript22 : GTerm := .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .app "pair" [.pub "?a1", .pub "?a2"]]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]]]]]]
def VCATranscriptI23 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]], VCATranscript22]
def K1_Transcript_HMAC31 : GTerm := .app "pair" [VCATranscriptI23, .app "union" [.app "pair" [.pub "Finish", .pub "NULL"], .app "union" [.app "pair" [.pub "Finish_Rsp", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.fresh 64, .fresh 63]]]], .app "pair" [.pub "Key_Exchange_Resp", .app "pair" [.pub "Key_Exchange_Resp", .app "pair" [.pub "?version", .app "pair" [.fresh 82, .app "pair" [.fresh 81, .pub "NULL"]]]]]]]]]
def resp_handshake_secret31 : GTerm := .app "hkdf" [.app "hmac" [.fresh 70, .pub "salt_o"], .app "h" [K1_Transcript_HMAC31], .pub "resp_hs_data"]
def init_handshake_secret33 : GTerm := .app "hkdf" [.app "hmac" [.fresh 70, .pub "salt_o"], .app "h" [K1_Transcript_HMAC31], .pub "init_hs_data"]
def in_finished_key31 : GTerm := .app "hkdf" [resp_handshake_secret31, .pub "?version", .pub "finished"]
def in_finished_key33 : GTerm := .app "hkdf" [init_handshake_secret33, .pub "?version", .pub "finished"]
def messageTranscript33 : GTerm := .app "union" [.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.fresh 64, .fresh 63]]]], .app "pair" [.pub "Key_Exchange_Resp", .app "pair" [.pub "Key_Exchange_Resp", .app "pair" [.pub "?version", .app "pair" [.fresh 82, .app "pair" [.fresh 81, .app "hmac" [.app "h" [K1_Transcript_HMAC31], in_finished_key31]]]]]]]
def K2_Transcript_HMAC33 : GTerm := .app "pair" [VCATranscriptI23, .app "union" [.app "pair" [.pub "Finish", .app "pair" [.pub "Finish", .app "pair" [.pub "?version", .pub "NULL"]]], .app "union" [.app "pair" [.pub "Finish_Rsp", .pub "NULL"], messageTranscript33]]]

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base

def i1 : transition.Input := ⟨.isend, (.pub "?version" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition :=
  reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?version") _ (by native_decide))

def i2 : transition.Input := ⟨.isend, (.pub "?ax" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition :=
  reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?ax") _ (by native_decide))

def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "?v1", .pub "?v2"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition :=
  reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "?v1", .pub "?v2"]) _ (by native_decide))

def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "?a1", .pub "?a2"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition :=
  reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "?a1", .pub "?a2"]) _ (by native_decide))

def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "?v1", .pub "?v2"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition :=
  reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "?v1", .pub "?v2"]) _ (by native_decide))

def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition :=
  reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "Version", .app "pair" [.pub "?v1", .pub "?v2"]]) _ (by native_decide))

def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "?a1", .pub "?a2"] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition :=
  reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "?a1", .pub "?a2"]) _ (by native_decide))

def i8 : transition.Input := ⟨.isend, (.app "union" [.pub "?C1", .pub "PSK"] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition :=
  reachable_step r7 i8 (Deriv.sound sig s7 (.app "union" [.pub "?C1", .pub "PSK"]) _ (by native_decide))

def i9 : transition.Input := ⟨.isend, (.app "union" [.pub "?C1", .pub "PSK"] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition :=
  reachable_step r8 i9 (Deriv.sound sig s8 (.app "union" [.pub "?C1", .pub "PSK"]) _ (by native_decide))

def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Version", .pub "1"] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition :=
  reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "Get_Version", .pub "1"]) _ (by native_decide))

def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition :=
  reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?version", .pub "?ax"]]) _ (by native_decide))

def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition :=
  reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]) _ (by native_decide))

def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .app "pair" [.pub "?a1", .pub "?a2"]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition :=
  reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?version", .app "pair" [.pub "?a1", .pub "?a2"]]]) _ (by native_decide))

def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition :=
  reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?version", .app "union" [.pub "?C1", .pub "PSK"]]]) _ (by native_decide))

def bs15 : TamarinDyLean.Replay.Bindings :=
  [(⟨"measure", .fresh⟩, .fresh 29),
   (⟨"oid", .fresh⟩, .fresh 28),
   (⟨"a1", .msg⟩, .pub "?a1"),
   (⟨"a2", .msg⟩, .pub "?a2"),
   (⟨"capabilities", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"v1", .msg⟩, .pub "?v1"),
   (⟨"v2", .msg⟩, .pub "?v2")]
def i15 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [15, 5, 7])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition :=
  reachable_step r14 i15 (TamarinDyLean.Replay.wf sig spdm_psk_refl.createDevice.deep bs15 (by native_decide) (by native_decide))

def bs16 : TamarinDyLean.Replay.Bindings :=
  [(⟨"measure", .fresh⟩, .fresh 35),
   (⟨"oid", .fresh⟩, .fresh 34),
   (⟨"a1", .msg⟩, .pub "?a1"),
   (⟨"a2", .msg⟩, .pub "?a2"),
   (⟨"capabilities", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"v1", .msg⟩, .pub "?v1"),
   (⟨"v2", .msg⟩, .pub "?v2")]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [17, 9, 13])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition :=
  reachable_step r15 i16 (TamarinDyLean.Replay.wf sig spdm_psk_refl.createDevice.deep bs16 (by native_decide) (by native_decide))

def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 47),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"AR", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"CR", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VR", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"])]
def i19 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [31, 37])⟩

def bs20 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 47),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VCATranscript", .msg⟩, VCATranscript20),
   (⟨"VR", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"optionsTranscript", .msg⟩, .pub "NULL"),
   (⟨"trash1", .msg⟩, .pub "NULL"),
   (⟨"trash2", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?version")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [49, 11, 1])⟩

def bs21 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 47),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"CR", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VCATranscript", .msg⟩, VCATranscript21),
   (⟨"optionsTranscript", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?version")]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [52, 23])⟩

def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 47),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"optionsTranscript", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?version")]
def i22 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [55, 21])⟩

def bs23 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"sid", .fresh⟩, .fresh 59),
   (⟨"tidI", .fresh⟩, .fresh 47),
   (⟨"AI", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"CI", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"VCATranscriptI", .msg⟩, VCATranscriptI23),
   (⟨"VI", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"axI", .msg⟩, .pub "?ax"),
   (⟨"digestR", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscriptI", .msg⟩, .pub "NULL"),
   (⟨"somePKR", .msg⟩, .pub "NULL"),
   (⟨"version", .msg⟩, .pub "?version")]
def i23 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [58])⟩

def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initNonce", .fresh⟩, .fresh 63),
   (⟨"initSessionId", .fresh⟩, .fresh 64),
   (⟨"oidI", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"sid", .fresh⟩, .fresh 59),
   (⟨"tid", .fresh⟩, .fresh 47),
   (⟨"VCATrancriptI", .msg⟩, VCATranscriptI23),
   (⟨"digestR", .msg⟩, .pub "NULL"),
   (⟨"gke", .msg⟩, .pub "NULL"),
   (⟨"messageTranscript", .msg⟩, messageTranscript24),
   (⟨"pkR", .msg⟩, .pub "NULL"),
   (⟨"version", .msg⟩, .pub "?version")]
def i24 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [62])⟩

def i25 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.fresh 64, .fresh 63]]] : GTerm).eval sig⟩

def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 70),
   (⟨"oid1", .fresh⟩, .fresh 28),
   (⟨"oid2", .fresh⟩, .fresh 34),
   (⟨"A1", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"A2", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C1", .msg⟩, .pub "?C1"),
   (⟨"C2", .msg⟩, .pub "?C1"),
   (⟨"V1", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"V2", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"])]
def i26 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [31, 37])⟩

def i30 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "Key_Exchange_Resp", .app "pair" [.pub "?version", .app "pair" [.fresh 82, .app "pair" [.fresh 81, .app "hmac" [.app "h" [K1_Transcript_HMAC31], in_finished_key31]]]]], resp_handshake_secret31] : GTerm).eval sig⟩

def bs31 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 64),
   (⟨"key", .fresh⟩, .fresh 70),
   (⟨"oidI", .fresh⟩, .fresh 28),
   (⟨"oidR", .fresh⟩, .fresh 34),
   (⟨"sid", .fresh⟩, .fresh 59),
   (⟨"tid", .fresh⟩, .fresh 47),
   (⟨"K1_Transcript_HMAC", .msg⟩, K1_Transcript_HMAC31),
   (⟨"VCATrancriptI", .msg⟩, VCATranscriptI23),
   (⟨"digest", .msg⟩, .pub "NULL"),
   (⟨"in_finished_key", .msg⟩, in_finished_key31),
   (⟨"messageTranscript", .msg⟩, messageTranscript31),
   (⟨"respNonce", .msg⟩, .fresh 81),
   (⟨"respSessionId", .msg⟩, .fresh 82),
   (⟨"resp_handshake_secret", .msg⟩, resp_handshake_secret31),
   (⟨"rsp", .msg⟩, .pub "NULL"),
   (⟨"somepkR", .msg⟩, .pub "NULL"),
   (⟨"version", .msg⟩, .pub "?version")]
def i31 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [66, 72, 87])⟩

def i32 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "Finish", .app "pair" [.pub "?version", .app "hmac" [.app "h" [K2_Transcript_HMAC33], in_finished_key33]]], init_handshake_secret33] : GTerm).eval sig⟩

end spdm_psk_refl.Replay.Handshake
