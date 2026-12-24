-- The replay of Tamarin's trace for lemma `can_reach_req_cert_init` of `corpus-large/usenix23-spdm-device-attestation/device_attestation_corpus+Sanity+fast.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplayModel`. Regenerate instead of editing.
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "Sanity,fast"
set_option tamarin.namespaceSuffix "_device_attestation"

namespace initphase_device_attestation.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Version", .pub "?VR"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?C" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "?V" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.pub "?A" : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.pub "?CR.1" : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.pub "?VR.1" : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.pub "?AR" : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Digest", .pub "?vx.1"] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.pub "?C.1" : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.pub "?V.1" : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.pub "?A.1" : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx.1", .pub "?AI"]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.pub "?ax.1" : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx.1", .pub "?CI"]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "Get_Version", .pub "1"] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.pub "?vx" : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 36)]
def i19 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 42), (⟨"oid", .fresh⟩, .fresh 41), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V")]
def i20 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [3, 5, 7])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 48), (⟨"oid", .fresh⟩, .fresh 47), (⟨"A", .msg⟩, .pub "?AR"), (⟨"C", .msg⟩, .pub "?CR.1"), (⟨"V", .msg⟩, .pub "?VR.1")]
def i21 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [9, 11, 13])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"AR", .msg⟩, .pub "?AR"), (⟨"C", .msg⟩, .pub "?C"), (⟨"CR", .msg⟩, .pub "?CR.1"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VR", .msg⟩, .pub "?VR.1")]
def i22 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [44, 50])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Capabilities", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]]]]), (⟨"VR", .msg⟩, .pub "?VR"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"trash1", .msg⟩, .pub "NULL"), (⟨"trash2", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i23 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [55, 1, 31])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"CR", .msg⟩, .pub "?CR"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx")]
def i24 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [58, 33])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx")]
def i25 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [61, 35])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"digest", .msg⟩, .pub "NULL"), (⟨"getdig", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]), (⟨"somepkR", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i26 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [64])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"measure", .fresh⟩, .fresh 69), (⟨"oid", .fresh⟩, .fresh 68), (⟨"A", .msg⟩, .pub "?A.1"), (⟨"C", .msg⟩, .pub "?C.1"), (⟨"V", .msg⟩, .pub "?V.1")]
def i27 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [17, 19, 21])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 68), (⟨"tid", .fresh⟩, .fresh 74), (⟨"A", .msg⟩, .pub "?A.1"), (⟨"C", .msg⟩, .pub "?C.1"), (⟨"V", .msg⟩, .pub "?V.1")]
def i28 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [71, 29])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 68), (⟨"tid", .fresh⟩, .fresh 74), (⟨"A", .msg⟩, .pub "?A.1"), (⟨"C", .msg⟩, .pub "?C.1"), (⟨"CI", .msg⟩, .pub "?CI"), (⟨"V", .msg⟩, .pub "?V.1"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V.1"]]]]]), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx.1")]
def i29 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [76, 27])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 68), (⟨"tid", .fresh⟩, .fresh 74), (⟨"A", .msg⟩, .pub "?A.1"), (⟨"AI", .msg⟩, .pub "?AI"), (⟨"C", .msg⟩, .pub "?C.1"), (⟨"V", .msg⟩, .pub "?V.1"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx.1", .pub "?C.1"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx.1", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V.1"]]]]]), (⟨"ax", .msg⟩, .pub "?ax.1"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]]), (⟨"vx", .msg⟩, .pub "?vx.1")]
def i30 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [79, 23, 25])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 84), (⟨"oid", .fresh⟩, .fresh 68), (⟨"rootkey", .fresh⟩, .fresh 36), (⟨"A", .msg⟩, .pub "?A.1"), (⟨"C", .msg⟩, .pub "?C.1"), (⟨"V", .msg⟩, .pub "?V.1")]
def i31 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [71, 38])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 84), (⟨"oid", .fresh⟩, .fresh 68), (⟨"tid", .fresh⟩, .fresh 74), (⟨"A", .msg⟩, .pub "?A.1"), (⟨"C", .msg⟩, .pub "?C.1"), (⟨"V", .msg⟩, .pub "?V.1"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx.1", .pub "?ax.1"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx.1", .pub "?C.1"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx.1", .pub "?CI"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx.1", .pub "?AI"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?V.1"]]]]]]]), (⟨"ax", .msg⟩, .pub "?ax.1"), (⟨"cert", .msg⟩, .app "sign" [.app "pair" [.fresh 68, .app "pk" [.fresh 84]], .fresh 36]), (⟨"dig", .msg⟩, .pub "NULL"), (⟨"getdig", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]), (⟨"somepkI", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx.1")]
def i32 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [82, 88, 15])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [.app "sign" [.app "pair" [.fresh 68, .app "pk" [.fresh 84]], .fresh 36]]]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]]), (⟨"anyDigest", .msg⟩, .pub "NULL"), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"dig", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]), (⟨"somecert", .msg⟩, .app "sign" [.app "pair" [.fresh 68, .app "pk" [.fresh 84]], .fresh 36]), (⟨"somepkR", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i34 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [66, 94])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 41), (⟨"oidR", .fresh⟩, .fresh 47), (⟨"tid", .fresh⟩, .fresh 53), (⟨"A", .msg⟩, .pub "?A"), (⟨"C", .msg⟩, .pub "?C"), (⟨"V", .msg⟩, .pub "?V"), (⟨"VCATranscript", .msg⟩, .app "union" [.app "pair" [.pub "Algorithms", .app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]], .app "union" [.app "pair" [.pub "Capabilities", .app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]], .app "union" [.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx", .pub "?C"]]], .app "union" [.app "pair" [.pub "Get_Version", .app "pair" [.pub "Get_Version", .pub "1"]], .app "union" [.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx", .pub "?A"]]], .app "pair" [.pub "Version", .app "pair" [.pub "Version", .pub "?VR"]]]]]]]), (⟨"ax", .msg⟩, .pub "?ax"), (⟨"digest", .msg⟩, .app "h" [.app "sign" [.app "pair" [.fresh 68, .app "pk" [.fresh 84]], .fresh 36]]), (⟨"getcert", .msg⟩, .pub "NULL"), (⟨"optionsTranscript", .msg⟩, .app "union" [.app "pair" [.pub "Certificate", .pub "NULL"], .app "union" [.app "pair" [.pub "Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Digest", .app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "h" [.app "sign" [.app "pair" [.fresh 68, .app "pk" [.fresh 84]], .fresh 36]]]]], .app "union" [.app "pair" [.pub "Get_Challenge", .pub "NULL"], .app "union" [.app "pair" [.pub "Get_Digest", .app "pair" [.pub "Get_Digest", .pub "?vx"]], .app "pair" [.pub "Get_Measurement", .pub "NULL"]]]]]]), (⟨"somepkR", .msg⟩, .pub "NULL"), (⟨"vx", .msg⟩, .pub "?vx")]
def i35 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [96])⟩
def s35 : ExecTrace := runStep transition s34 i35

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Version", .pub "?VR"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?C") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "?V") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.pub "?A") _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.pub "?CR.1") _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.pub "?VR.1") _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.pub "?AR") _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Get_Digest", .pub "?vx.1"]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.pub "?C.1") _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.pub "?V.1") _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.pub "?A.1") _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "?vx.1", .pub "?AI"]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.pub "?ax.1") _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "?vx.1", .pub "?CI"]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "Get_Version", .pub "1"]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.pub "?vx") _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "Capabilities", .app "pair" [.pub "?vx", .pub "?CR"]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "Algorithms", .app "pair" [.pub "?vx", .pub "?ax"]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig initphase_device_attestation.CreateRootCert.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Version_FirstRequest.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Capabilities_Request.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Algorithms_Request.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Algorithms_ProcessResponse.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Digest_Request.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig initphase_device_attestation.createDevice.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Version_FirstResponse.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Capabilities_Response.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Algorithms_Response.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig initphase_device_attestation.getCertHonest.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig initphase_device_attestation.R_Digest_Response.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.app "pair" [.pub "Digest", .app "pair" [.pub "?vx", .app "snd" [.app "snd" [.sent 92]]]]) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Digest_ReceiveUnknownDigest.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig initphase_device_attestation.I_Certificate_Request.deep bs35 (by native_decide) (by native_decide))

theorem reachable : s35.Reachable transition := r35

theorem linear : Linear TamarinDyLean.DFact s35 := linear_of_nodup s35 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s35).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s35 initphase_device_attestation.can_reach_req_cert_init.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s35))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s35 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : initphase_device_attestation.can_reach_req_cert_init := (semantics_iff initphase_device_attestation.can_reach_req_cert_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s35, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s35) (by native_decide)⟩
end initphase_device_attestation.Replay
