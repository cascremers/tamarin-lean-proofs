import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.Handshake

namespace spdm_psk_refl.Replay.mutual_authentication
open DY Tamarin Handshake

def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidI", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 40),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"AI", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"CI", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VI", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"])]
def i17 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [31, 37, 19])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition :=
  reachable_step r16 i17 (TamarinDyLean.Replay.wf sig spdm_psk_refl.R_Version_FirstResponse.deep bs17 (by native_decide) (by native_decide))

def bs18 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidI", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 40),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"CI", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VCATranscript", .msg⟩, VCATranscript18),
   (⟨"optionsTranscript", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?version")]
def i18 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [42, 27])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition :=
  reachable_step r17 i18 (TamarinDyLean.Replay.wf sig spdm_psk_refl.R_Capabilities_Response.deep bs18 (by native_decide) (by native_decide))

def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition :=
  reachable_step r18 i19 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_Version_FirstRequest.deep bs19 (by native_decide) (by native_decide))

def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition :=
  reachable_step r19 i20 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_Capabilities_Request.deep bs20 (by native_decide) (by native_decide))

def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition :=
  reachable_step r20 i21 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_Algorithms_Request.deep bs21 (by native_decide) (by native_decide))

def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition :=
  reachable_step r21 i22 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_Algorithms_ProcessResponse.deep bs22 (by native_decide) (by native_decide))

def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition :=
  reachable_step r22 i23 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_Spawn_new_PK_Session.deep bs23 (by native_decide) (by native_decide))

def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition :=
  reachable_step r23 i24 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_PSK_Request.deep bs24 (by native_decide) (by native_decide))

def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition :=
  reachable_step r24 i25 (Deriv.sound sig s24 (.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "?version", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 67]]], .app "snd" [.app "snd" [.app "snd" [.sent 67]]]]]]) _ (by native_decide))

def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition :=
  reachable_step r25 i26 (TamarinDyLean.Replay.wf sig spdm_psk_refl.sharePSK.deep bs26 (by native_decide) (by native_decide))

def bs27 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 28),
   (⟨"oidI", .fresh⟩, .fresh 34),
   (⟨"tid", .fresh⟩, .fresh 40),
   (⟨"A", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"AI", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"C", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"V", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"VCATranscript", .msg⟩, VCATranscript27),
   (⟨"ax", .msg⟩, .pub "?ax"),
   (⟨"optionsTranscript", .msg⟩, .pub "NULL"),
   (⟨"vx", .msg⟩, .pub "?version")]
def i27 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [45, 25, 3])⟩
def s27 : ExecTrace := runStep transition s26 i27
theorem r27 : s27.Reachable transition :=
  reachable_step r26 i27 (TamarinDyLean.Replay.wf sig spdm_psk_refl.R_Algorithms_Response.deep bs27 (by native_decide) (by native_decide))

def bs28 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 34),
   (⟨"oidR", .fresh⟩, .fresh 28),
   (⟨"sid", .fresh⟩, .fresh 77),
   (⟨"tidR", .fresh⟩, .fresh 40),
   (⟨"AR", .msg⟩, .app "pair" [.pub "?a1", .pub "?a2"]),
   (⟨"CR", .msg⟩, .app "union" [.pub "?C1", .pub "PSK"]),
   (⟨"VCATranscriptR", .msg⟩, VCATranscriptI23),
   (⟨"VR", .msg⟩, .app "pair" [.pub "?v1", .pub "?v2"]),
   (⟨"axR", .msg⟩, .pub "?ax"),
   (⟨"digestI", .msg⟩, .pub "NULL"),
   (⟨"optionsTranscriptR", .msg⟩, .pub "NULL"),
   (⟨"pubKI", .msg⟩, .pub "NULL"),
   (⟨"version", .msg⟩, .pub "?version")]
def i28 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [75])⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r28 : s28.Reachable transition :=
  reachable_step r27 i28 (TamarinDyLean.Replay.wf sig spdm_psk_refl.R_Spawn_new_PK_Session.deep bs28 (by native_decide) (by native_decide))

def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 70),
   (⟨"oidI", .fresh⟩, .fresh 34),
   (⟨"oidR", .fresh⟩, .fresh 28),
   (⟨"respNonce", .fresh⟩, .fresh 81),
   (⟨"respSessionId", .fresh⟩, .fresh 82),
   (⟨"sid", .fresh⟩, .fresh 77),
   (⟨"tidR", .fresh⟩, .fresh 40),
   (⟨"VCATrancript", .msg⟩, VCATranscriptI23),
   (⟨"gke", .msg⟩, .pub "NULL"),
   (⟨"initNonce", .msg⟩, .fresh 63),
   (⟨"initSessionId", .msg⟩, .fresh 64),
   (⟨"ker", .msg⟩, .pub "NULL"),
   (⟨"messageTranscript", .msg⟩, messageTranscript29),
   (⟨"somedigestI", .msg⟩, .pub "NULL"),
   (⟨"somepkI", .msg⟩, .pub "NULL"),
   (⟨"version", .msg⟩, .pub "?version")]
def i29 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [80, 73, 69])⟩
def s29 : ExecTrace := runStep transition s28 i29
theorem r29 : s29.Reachable transition :=
  reachable_step r28 i29 (TamarinDyLean.Replay.wf sig spdm_psk_refl.R_PSK_Response_withNonce.deep bs29 (by native_decide) (by native_decide))

def s30 : ExecTrace := runStep transition s29 i30
theorem r30 : s30.Reachable transition :=
  reachable_step r29 i30 (Deriv.sound sig s29 (.sent 85) _ (by native_decide))

def s31 : ExecTrace := runStep transition s30 i31
theorem r31 : s31.Reachable transition :=
  reachable_step r30 i31 (TamarinDyLean.Replay.wf sig spdm_psk_refl.I_PSK_ProcessAndVerify_Finish.deep bs31 (by native_decide) (by native_decide))

def s32 : ExecTrace := runStep transition s31 i32
theorem r32 : s32.Reachable transition :=
  reachable_step r31 i32 (Deriv.sound sig s31 (.sent 90) _ (by native_decide))

def bs33 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 70),
   (⟨"kuid", .fresh⟩, .fresh 93),
   (⟨"oidI", .fresh⟩, .fresh 34),
   (⟨"oidR", .fresh⟩, .fresh 28),
   (⟨"sid", .fresh⟩, .fresh 77),
   (⟨"tidR", .fresh⟩, .fresh 40),
   (⟨"K2_Transcript_HMAC", .msg⟩, K2_Transcript_HMAC33),
   (⟨"VCATrancript", .msg⟩, VCATranscriptI23),
   (⟨"bindSid", .msg⟩, .app "sid" [.fresh 64, .fresh 82]),
   (⟨"digest_init", .msg⟩, .pub "NULL"),
   (⟨"handshake_secret", .msg⟩, .app "hmac" [.fresh 70, .pub "salt_o"]),
   (⟨"in_finished_key", .msg⟩, in_finished_key33),
   (⟨"init_finished_key", .msg⟩, in_finished_key33),
   (⟨"init_handshake_secret", .msg⟩, init_handshake_secret33),
   (⟨"messageTranscript", .msg⟩, messageTranscript33),
   (⟨"resp_finished_key", .msg⟩, in_finished_key31),
   (⟨"somepkI", .msg⟩, .pub "NULL"),
   (⟨"version", .msg⟩, .pub "?version")]
def i33 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [84, 73, 92])⟩
def s33 : ExecTrace := runStep transition s32 i33
theorem r33 : s33.Reachable transition :=
  reachable_step r32 i33 (TamarinDyLean.Replay.wf sig spdm_psk_refl.R_FinishPSK_Response.deep bs33 (by native_decide) (by native_decide))

theorem linear : Linear TamarinDyLean.DFact s33 := linear_of_nodup s33 (by native_decide)
theorem restrictions : theoryData.restrictionsHold s33 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem refutation : ¬ spdm_psk_refl.mutual_authentication := by
  intro h
  have all := (semantics_iff spdm_psk_refl.mutual_authentication.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h
  exact TamarinDyLean.ev_false (actionAt_iff s33) (by native_decide) (all s33 r33 linear restrictions)

end spdm_psk_refl.Replay.mutual_authentication
