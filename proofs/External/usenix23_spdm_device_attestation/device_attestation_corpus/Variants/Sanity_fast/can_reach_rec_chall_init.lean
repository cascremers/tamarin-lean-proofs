import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplaySetup

/- Follow the measurement replay through certificate receipt. The requester
then issues a challenge. The peer holds a certificate obtained from
getCertAttacker, which also supplies the signing key. -/
namespace initphase_device_attestation.Replay.can_reach_rec_chall_init
open DY Tamarin

def certificate : GTerm := .app "sign" [.app "pair" [.fresh 26, .app "pk" [.fresh 51]], .fresh 46]
def certificateEntry : GTerm := .app "pair" [.pub "Certificate", .app "pair" [.pub "Certificate", .app "pair" [.pub "?vx", certificate]]]
def digestEntry : GTerm := .app "pair" [.pub "Digest", .app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [certificate]]]]
def VCATranscript15 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Capabilities", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]]]]
def VCATranscript16 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]
def optionsTranscript22 : GTerm := .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]
def optionsTranscript23 : GTerm := .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]
def optionsTranscript15 : GTerm := .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]
def optionsTranscript24 : GTerm := .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [digestEntry, .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]
def optionsTranscript25 : GTerm := .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [digestEntry, .app "union" [.app "pair" [.pub "Get_Certificate", .app "pair" [.pub "Get_Certificate", .pub "?vx"]], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]
def VCATranscript17 : GTerm := .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]
def optionsTranscript26 : GTerm := .app "union" [certificateEntry, .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [digestEntry, .app "union" [.app "pair" [.pub "Get_Certificate", .app "pair" [.pub "Get_Certificate", .pub "?vx"]], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]
def VCATranscript22 : GTerm := .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], VCATranscript17]
def postRequest : GTerm := .app "union" [certificateEntry, .app "union" [digestEntry, .app "union" [.app "pair" [.pub "Get_Certificate", .app "pair" [.pub "Get_Certificate", .pub "?vx"]], .app "union" [.app "pair" [.pub "Get_Challenge", .app "pair" [.pub "Get_Challenge", .app "pair" [.pub "?vx", .fresh 69]]], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]
def signedTranscript : GTerm := .app "pair" [.pub "?vx", .app "pair" [.pub "Responder_Signing", .app "pair" [VCATranscript22, .app "union" [.app "pair" [.pub "Challenge", .app "pair" [.pub "Challenge", .app "pair" [.pub "?vx", .pub "NULL"]]], postRequest]]]]

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base

def i1 : transition.Input := ⟨.isend, (.pub "?vx" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition :=
  reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?vx") _ (by native_decide))

def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition :=
  reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]) _ (by native_decide))

def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition :=
  reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]) _ (by native_decide))

def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "Version", .pub "?VR"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition :=
  reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "Version", .pub "?VR"]) _ (by native_decide))

def i5 : transition.Input := ⟨.isend, (.pub "?C" : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition :=
  reachable_step r4 i5 (Deriv.sound sig s4 (.pub "?C") _ (by native_decide))

def i6 : transition.Input := ⟨.isend, (.pub "?V" : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition :=
  reachable_step r5 i6 (Deriv.sound sig s5 (.pub "?V") _ (by native_decide))

def i7 : transition.Input := ⟨.isend, (.pub "?A" : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition :=
  reachable_step r6 i7 (Deriv.sound sig s6 (.pub "?A") _ (by native_decide))

def i8 : transition.Input := ⟨.isend, (.pub "?CR.1" : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition :=
  reachable_step r7 i8 (Deriv.sound sig s7 (.pub "?CR.1") _ (by native_decide))

def i9 : transition.Input := ⟨.isend, (.pub "?VR.1" : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition :=
  reachable_step r8 i9 (Deriv.sound sig s8 (.pub "?VR.1") _ (by native_decide))

def i10 : transition.Input := ⟨.isend, (.pub "?AR" : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition :=
  reachable_step r9 i10 (Deriv.sound sig s9 (.pub "?AR") _ (by native_decide))

def bs11 : TamarinDyLean.Replay.Bindings :=
  [(⟨"measure", .fresh⟩, .fresh 21),
   (⟨"oid", .fresh⟩, .fresh 20),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [9, 11, 13])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition :=
  reachable_step r10 i11 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs11 (by native_decide) (by native_decide))

def bs12 : TamarinDyLean.Replay.Bindings :=
  [(⟨"measure", .fresh⟩, .fresh 27),
   (⟨"oid", .fresh⟩, .fresh 26),
   (⟨"A", .msg⟩, .pub "?AR"),
   (⟨"C", .msg⟩, .pub "?CR.1"),
   (⟨"V", .msg⟩, .pub "?VR.1")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [15, 17, 19])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition :=
  reachable_step r11 i12 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs12 (by native_decide) (by native_decide))

def i13 : transition.Input := ⟨.isend, (.fresh 26 : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition :=
  reachable_step r12 i13 (Deriv.sound sig s12 (.sent 31) _ (by native_decide))

def bs14 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"AR", .msg⟩, .pub "?AR"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"CR", .msg⟩, .pub "?CR.1"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VR", .msg⟩, .pub "?VR.1")]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [23, 29])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition :=
  reachable_step r13 i14 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Version_FirstRequest.deep bs14 (by native_decide) (by native_decide))

def bs15 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript15),
   (⟨"VR", .msg⟩, .pub "?VR"),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript15),
   (⟨"trash1", .msg⟩, .pub "NULL"),
   (⟨"trash2", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [36, 7, 1])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition :=
  reachable_step r14 i15 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Capabilities_Request.deep bs15 (by native_decide) (by native_decide))

def bs16 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"CR", .msg⟩, .pub "?CR"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript16),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript15),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i16 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [39, 5])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition :=
  reachable_step r15 i16 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Algorithms_Request.deep bs16 (by native_decide) (by native_decide))

def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript17),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript15),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i17 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [42, 3])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition :=
  reachable_step r16 i17 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Algorithms_ProcessResponse.deep bs17 (by native_decide) (by native_decide))

def bs18 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 46)]
def i18 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition :=
  reachable_step r17 i18 (TamarinDyLean.Replay.wf sig initphase_device_attestation.CreateRootCert.deep bs18 (by native_decide) (by native_decide))

def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 51),
   (⟨"oid", .fresh⟩, .fresh 26),
   (⟨"rootkey", .fresh⟩, .fresh 46)]
def i19 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [33, 48])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition :=
  reachable_step r18 i19 (TamarinDyLean.Replay.wf sig initphase_device_attestation.getCertAttacker.deep bs19 (by native_decide) (by native_decide))

def i20 : transition.Input := ⟨.isend, (.app "pair" [.pub "Certificate", .app "pair" [.pub "?vx", certificate]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition :=
  reachable_step r19 i20 (Deriv.sound sig s19 (.app "pair" [.pub "Certificate", .app "pair" [.pub "?vx", .app "snd" [.app "snd" [.sent 54]]]]) _ (by native_decide))

def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [certificate]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition :=
  reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [.app "snd" [.app "snd" [.sent 54]]]]]) _ (by native_decide))

def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"digest", .msg⟩, .pub "NULL"),
   (⟨"getdig", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript22),
   (⟨"somepkR", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i22 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [45])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition :=
  reachable_step r21 i22 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Digest_Request.deep bs22 (by native_decide) (by native_decide))

def bs23 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"anyDigest", .msg⟩, .pub "NULL"),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"dig", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript23),
   (⟨"somecert", .msg⟩, certificate),
   (⟨"somepkR", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i23 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [60, 58])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition :=
  reachable_step r22 i23 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Digest_ReceiveUnknownDigest.deep bs23 (by native_decide) (by native_decide))

def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"digest", .msg⟩, .app "h" [certificate]),
   (⟨"getcert", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript24),
   (⟨"somepkR", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i24 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [63])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition :=
  reachable_step r23 i24 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Certificate_Request.deep bs24 (by native_decide) (by native_decide))

def bs25 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 51),
   (⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"rootkey", .fresh⟩, .fresh 46),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"digest", .msg⟩, .app "h" [certificate]),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript25),
   (⟨"somepkR", .msg⟩, .pub "NULL"),
   (⟨"tcert", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?vx")]
def i25 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [65, 48, 56])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition :=
  reachable_step r24 i25 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Certificate_ProcessAndVerify.deep bs25 (by native_decide) (by native_decide))

def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"nonce", .fresh⟩, .fresh 69),
   (⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"digest", .msg⟩, .app "h" [certificate]),
   (⟨"somepkR", .msg⟩, .app "pk" [.fresh 51]),
   (⟨"vx", .msg⟩, .pub "?vx"),
   (⟨"getchal", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscript", .msg⟩, optionsTranscript26)]
def i26 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [68])⟩
def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition :=
  reachable_step r25 i26 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Challenge_Request.deep bs26 (by native_decide) (by native_decide))

def i27 : transition.Input := ⟨.isend, (.app "pair" [.pub "Challenge", .app "pair" [.pub "?vx", .app "sign" [.app "h" [signedTranscript], .fresh 51]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
theorem r27 : s27.Reachable transition :=
  reachable_step r26 i27 (Deriv.sound sig s26 (.app "pair" [.pub "Challenge", .app "pair" [.pub "?vx", .app "sign" [.app "h" [.app "pair" [.pub "?vx", .app "pair" [.pub "Responder_Signing", .app "pair" [.app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]], .app "union" [.app "pair" [.pub "Challenge", .app "pair" [.pub "Challenge", .app "pair" [.pub "?vx", .pub "NULL"]]], .app "union" [.app "pair" [.pub "Certificate", .app "pair" [.pub "Certificate", .app "pair" [.pub "?vx", .app "snd" [.app "snd" [.sent 54]]]]], .app "union" [.app "pair" [.pub "Digest", .app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [.app "snd" [.app "snd" [.sent 54]]]]]], .app "union" [.app "pair" [.pub "Get_Certificate", .app "pair" [.pub "Get_Certificate", .pub "?vx"]], .app "union" [.app "pair" [.pub "Get_Challenge", .app "pair" [.pub "Get_Challenge", .app "pair" [.pub "?vx", .app "snd" [.app "snd" [.sent 72]]]]], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]]]]], .app "fst" [.sent 54]]]]) _ (by native_decide))

def i28 : transition.Input := ⟨.isend, (.pub "?vx" : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r28 : s28.Reachable transition :=
  reachable_step r27 i28 (Deriv.sound sig s27 (.pub "?vx") _ (by native_decide))

def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 20),
   (⟨"oidR", .fresh⟩, .fresh 26),
   (⟨"tid", .fresh⟩, .fresh 34),
   (⟨"A", .msg⟩, .pub "?A"),
   (⟨"C", .msg⟩, .pub "?C"),
   (⟨"V", .msg⟩, .pub "?V"),
   (⟨"VCATranscript", .msg⟩, VCATranscript22),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"digest", .msg⟩, .app "h" [certificate]),
   (⟨"somepkR", .msg⟩, .app "pk" [.fresh 51]),
   (⟨"vx", .msg⟩, .pub "?vx"),
   (⟨"ltkR", .msg⟩, .fresh 51),
   (⟨"M1_transcript", .msg⟩, signedTranscript),
   (⟨"chal", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscript", .msg⟩, postRequest)]
def i29 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [71, 74, 76])⟩
def s29 : ExecTrace := runStep transition s28 i29
theorem r29 : s29.Reachable transition :=
  reachable_step r28 i29 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Challenge_ProcessAndVerify.deep bs29 (by native_decide) (by native_decide))

theorem linear : Linear TamarinDyLean.DFact s29 := linear_of_nodup s29 (by native_decide)
theorem restrictions : theoryData.restrictionsHold s29 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem proof : initphase_device_attestation.can_reach_rec_chall_init :=
  (semantics_iff initphase_device_attestation.can_reach_rec_chall_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s29,r29,linear,restrictions,TamarinDyLean.ev_true (actionAt_iff s29) (by native_decide)⟩

end initphase_device_attestation.Replay.can_reach_rec_chall_init
