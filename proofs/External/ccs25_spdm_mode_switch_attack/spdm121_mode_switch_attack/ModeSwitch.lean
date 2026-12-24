import External.ccs25_spdm_mode_switch_attack.spdm121_mode_switch_attack.Theory
import TamarinDyLean.Replay.Semantics

/- A single device takes both roles. After a certificate key exchange,
the requester and responder switch to the PSK finish rules (s42).
The other branch starts at s4. With no requester, the network uses
the public generator in the request, so the shared DH value equals
the responder's public share. The derivation in r56 reconstructs the
finish message from public data and the responder's outputs. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

#tamarin_dylean composition_spdm.deep as composition_spdm.Replay
namespace composition_spdm.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
private def msg0 : GTerm := .app "union" [.pub "1", .pub "PSK"]
def i1 : transition.Input := ⟨.isend, (msg0 : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
private def msg1 : GTerm := .app "pair" [.pub "1", .pub "1"]
def i2 : transition.Input := ⟨.isend, (msg1 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (msg1 : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3

def bs4 : TamarinDyLean.Replay.Bindings :=
  [(⟨"measure", .fresh⟩, .fresh 7),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"a1", .msg⟩, .pub "1"),
  (⟨"a2", .msg⟩, .pub "1"),
  (⟨"capabilities", .msg⟩, msg0),
  (⟨"v1", .msg⟩, .pub "1"),
  (⟨"v2", .msg⟩, .pub "1")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 3, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4

def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"AR", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"CR", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VR", .msg⟩, msg1)]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 9])⟩
def s5 : ExecTrace := runStep transition s4 i5
private def msg2 : GTerm := .app "pair" [.pub "Get_Version", .pub "1"]
def i6 : transition.Input := ⟨.isend, (msg2 : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6

def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg1),
  (⟨"AI", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"CI", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VI", .msg⟩, msg1)]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9, 9, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7
private def msg3 : GTerm := .app "pair" [.pub "Version", msg1]
def i8 : transition.Input := ⟨.isend, (msg3 : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
private def msg4 : GTerm := .app "pair" [.pub "Algorithms", .pub "NULL"]
private def msg5 : GTerm := .app "pair" [.pub "Capabilities", .pub "NULL"]
private def msg6 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]
private def msg7 : GTerm := .app "pair" [.pub "Certificate", .pub "NULL"]
private def msg8 : GTerm := .app "pair" [.pub "Challenge", .pub "NULL"]
private def msg9 : GTerm := .app "pair" [.pub "Digest", .pub "NULL"]
private def msg10 : GTerm := .app "pair" [.pub "Get_Certificate", .pub "NULL"]
private def msg11 : GTerm := .app "pair" [.pub "Get_Challenge", .pub "NULL"]
private def msg12 : GTerm := .app "pair" [.pub "Get_Digest", .pub "NULL"]
private def msg13 : GTerm := .app "pair" [.pub "Get_Measurement", .pub "NULL"]
private def msg14 : GTerm := .app "pair" [.pub "Get_Version", msg2]
private def msg15 : GTerm := .app "union" [msg12, msg13]
private def msg16 : GTerm := .app "union" [msg14, msg6]
private def msg17 : GTerm := .app "union" [msg11, msg15]
private def msg18 : GTerm := .app "union" [msg5, msg16]
private def msg19 : GTerm := .app "union" [msg10, msg17]
private def msg20 : GTerm := .app "union" [msg4, msg18]
private def msg21 : GTerm := .app "union" [msg9, msg19]
private def msg22 : GTerm := .app "union" [msg8, msg21]
private def msg23 : GTerm := .app "union" [msg7, msg22]

def bs10 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg20),
  (⟨"VR", .msg⟩, msg1),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"trash1", .msg⟩, .pub "NULL"),
  (⟨"trash2", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i10 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [14, 23, 25])⟩
def s10 : ExecTrace := runStep transition s9 i10
private def msg24 : GTerm := .app "pair" [.pub "1", msg0]
private def msg25 : GTerm := .app "pair" [.pub "Get_Capabilities", msg24]
def i11 : transition.Input := ⟨.isend, (msg25 : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
private def msg26 : GTerm := .app "pair" [.pub "Version", msg3]
private def msg27 : GTerm := .app "union" [msg6, msg26]
private def msg28 : GTerm := .app "union" [msg14, msg27]
private def msg29 : GTerm := .app "union" [msg4, msg28]

def bs12 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"CI", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg29),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"vx", .msg⟩, .pub "1")]
def i12 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [20, 30])⟩
def s12 : ExecTrace := runStep transition s11 i12
private def msg30 : GTerm := .app "pair" [.pub "Capabilities", msg24]
def i13 : transition.Input := ⟨.isend, (msg30 : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
private def msg31 : GTerm := .app "pair" [.pub "Get_Capabilities", msg25]
private def msg32 : GTerm := .app "union" [msg14, msg26]
private def msg33 : GTerm := .app "union" [msg31, msg32]
private def msg34 : GTerm := .app "union" [msg4, msg33]

def bs14 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"CR", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg34),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"vx", .msg⟩, .pub "1")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [27, 35])⟩
def s14 : ExecTrace := runStep transition s13 i14
private def msg35 : GTerm := .app "pair" [.pub "1", msg1]
private def msg36 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg35]
def i15 : transition.Input := ⟨.isend, (msg36 : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
private def msg37 : GTerm := .app "pair" [.pub "Capabilities", msg30]
private def msg38 : GTerm := .app "union" [msg37, msg33]

def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg1),
  (⟨"AI", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg38),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"vx", .msg⟩, .pub "1")]
def i17 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [32, 40, 42])⟩
def s17 : ExecTrace := runStep transition s16 i17
private def msg39 : GTerm := .app "pair" [.pub "Algorithms", msg1]
def i18 : transition.Input := ⟨.isend, (msg39 : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
private def msg40 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg36]
private def msg41 : GTerm := .app "union" [msg40, msg26]
private def msg42 : GTerm := .app "union" [msg14, msg41]
private def msg43 : GTerm := .app "union" [msg31, msg42]
private def msg44 : GTerm := .app "union" [msg37, msg43]

def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg44),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"vx", .msg⟩, .pub "1")]
def i19 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [37, 47])⟩
def s19 : ExecTrace := runStep transition s18 i19

def bs20 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 50)]
def i20 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [])⟩
def s20 : ExecTrace := runStep transition s19 i20

def bs21 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"rootkey", .fresh⟩, .fresh 50),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1)]
def i21 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [9, 52])⟩
def s21 : ExecTrace := runStep transition s20 i21
private def msg45 : GTerm := .app "union" [msg11, msg13]
private def msg46 : GTerm := .app "pair" [.pub "Algorithms", msg39]
private def msg47 : GTerm := .app "union" [msg10, msg45]
private def msg48 : GTerm := .app "union" [msg9, msg47]
private def msg49 : GTerm := .app "union" [msg8, msg48]
private def msg50 : GTerm := .app "union" [msg7, msg49]
private def msg51 : GTerm := .app "union" [msg46, msg44]

def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg51),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, .pub "NULL"),
  (⟨"getdig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg50),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i22 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [49])⟩
def s22 : ExecTrace := runStep transition s21 i22
private def msg52 : GTerm := .app "pair" [.pub "Get_Digest", .pub "1"]
def i23 : transition.Input := ⟨.isend, (msg52 : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
private def msg53 : GTerm := .app "pk" [.fresh 55]
private def msg54 : GTerm := .app "pair" [.fresh 6, msg53]
private def msg55 : GTerm := .app "sign" [msg54, .fresh 50]
private def msg56 : GTerm := .app "union" [msg8, msg47]
private def msg57 : GTerm := .app "union" [msg7, msg56]

def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg51),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"cert", .msg⟩, msg55),
  (⟨"dig", .msg⟩, .pub "NULL"),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"getdig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg57),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i24 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [44, 59, 65])⟩
def s24 : ExecTrace := runStep transition s23 i24
private def msg58 : GTerm := .app "h" [msg55]
private def msg59 : GTerm := .app "pair" [.pub "1", msg58]
private def msg60 : GTerm := .app "pair" [.pub "Digest", msg59]
def i25 : transition.Input := ⟨.isend, (msg60 : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
private def msg61 : GTerm := .app "pair" [.pub "Get_Digest", msg52]
private def msg62 : GTerm := .app "union" [msg61, msg13]
private def msg63 : GTerm := .app "union" [msg11, msg62]
private def msg64 : GTerm := .app "union" [msg10, msg63]
private def msg65 : GTerm := .app "union" [msg8, msg64]
private def msg66 : GTerm := .app "union" [msg7, msg65]

def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg51),
  (⟨"anyDigest", .msg⟩, .pub "NULL"),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"dig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg66),
  (⟨"somecert", .msg⟩, msg55),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i26 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [62, 70])⟩
def s26 : ExecTrace := runStep transition s25 i26
private def msg67 : GTerm := .app "pair" [.pub "Digest", msg60]
private def msg68 : GTerm := .app "union" [msg67, msg63]
private def msg69 : GTerm := .app "union" [msg8, msg68]
private def msg70 : GTerm := .app "union" [msg7, msg69]

def bs27 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg51),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg58),
  (⟨"getcert", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg70),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i27 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [72])⟩
def s27 : ExecTrace := runStep transition s26 i27
private def msg71 : GTerm := .app "pair" [.pub "Get_Certificate", .pub "1"]
def i28 : transition.Input := ⟨.isend, (msg71 : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28

def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg51),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"cert", .msg⟩, msg55),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"getcert", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg69),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"tcert", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i29 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [67, 77, 59])⟩
def s29 : ExecTrace := runStep transition s28 i29
private def msg72 : GTerm := .app "pair" [.pub "1", msg55]
private def msg73 : GTerm := .app "pair" [.pub "Certificate", msg72]
def i30 : transition.Input := ⟨.isend, (msg73 : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
private def msg74 : GTerm := .app "pair" [.pub "Get_Certificate", msg71]
private def msg75 : GTerm := .app "union" [msg74, msg63]
private def msg76 : GTerm := .app "union" [msg67, msg75]
private def msg77 : GTerm := .app "union" [msg8, msg76]

def bs31 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"rootkey", .fresh⟩, .fresh 50),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg51),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg58),
  (⟨"optionsTranscript", .msg⟩, msg77),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"tcert", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i31 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [74, 52, 82])⟩
def s31 : ExecTrace := runStep transition s30 i31
private def msg78 : GTerm := .app "pair" [.pub "Certificate", msg73]
private def msg79 : GTerm := .app "union" [msg78, msg77]

def bs32 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tidI", .fresh⟩, .fresh 12),
  (⟨"AI", .msg⟩, msg1),
  (⟨"CI", .msg⟩, msg0),
  (⟨"VCATranscriptI", .msg⟩, msg51),
  (⟨"VI", .msg⟩, msg1),
  (⟨"axI", .msg⟩, .pub "1"),
  (⟨"digestR", .msg⟩, msg58),
  (⟨"optionsTranscriptI", .msg⟩, msg79),
  (⟨"somePKR", .msg⟩, msg53),
  (⟨"version", .msg⟩, .pub "1")]
def i32 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [84])⟩
def s32 : ExecTrace := runStep transition s31 i32

def bs33 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"AR", .msg⟩, msg1),
  (⟨"CR", .msg⟩, msg0),
  (⟨"VCATranscriptR", .msg⟩, msg51),
  (⟨"VR", .msg⟩, msg1),
  (⟨"axR", .msg⟩, .pub "1"),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscriptR", .msg⟩, msg79),
  (⟨"pubKI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i33 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [79])⟩
def s33 : ExecTrace := runStep transition s32 i33
private def msg80 : GTerm := .app "pair" [.pub "Finish", .pub "NULL"]
private def msg81 : GTerm := .app "pair" [.pub "Finish_Rsp", .pub "NULL"]
private def msg82 : GTerm := .app "pair" [.pub "Get_PSK_Exchange", .pub "NULL"]
private def msg83 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", .pub "NULL"]
private def msg84 : GTerm := .app "pair" [.pub "PSK_Exchange_Resp", .pub "NULL"]
private def msg85 : GTerm := .app "pair" [.pub "PSK_Finish", .pub "NULL"]
private def msg86 : GTerm := .app "pair" [.pub "PSK_Finish_Rsp", .pub "NULL"]
private def msg87 : GTerm := .app "union" [msg85, msg86]
private def msg88 : GTerm := .app "union" [msg84, msg87]
private def msg89 : GTerm := .app "union" [msg83, msg88]
private def msg90 : GTerm := .app "union" [msg82, msg89]
private def msg91 : GTerm := .app "union" [msg81, msg90]
private def msg92 : GTerm := .app "union" [msg80, msg91]

def bs34 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"newPrivKey", .fresh⟩, .fresh 94),
  (⟨"nonce", .fresh⟩, .fresh 93),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATrancriptI", .msg⟩, msg51),
  (⟨"digestR", .msg⟩, msg58),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript", .msg⟩, msg92),
  (⟨"pkR", .msg⟩, msg53),
  (⟨"version", .msg⟩, .pub "1")]
def i34 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [88])⟩
def s34 : ExecTrace := runStep transition s33 i34
private def msg93 : GTerm := .app "exp" [.pub "g", .fresh 94]
private def msg94 : GTerm := .app "pair" [.fresh 93, msg93]
private def msg95 : GTerm := .app "pair" [.fresh 95, msg94]
private def msg96 : GTerm := .app "pair" [.pub "1", msg95]
private def msg97 : GTerm := .app "pair" [.pub "Get_Key_Exchange", msg96]
def i35 : transition.Input := ⟨.isend, (msg97 : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
private def msg98 : GTerm := .app "union" [msg82, msg88]
private def msg99 : GTerm := .app "union" [msg81, msg98]
private def msg100 : GTerm := .app "union" [msg80, msg99]

def bs36 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltkR", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"respNonce", .fresh⟩, .fresh 101),
  (⟨"respPrivKey", .fresh⟩, .fresh 103),
  (⟨"respSessionId", .fresh⟩, .fresh 102),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"VCATrancript", .msg⟩, msg51),
  (⟨"certR", .msg⟩, msg55),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"initSessionId", .msg⟩, .fresh 95),
  (⟨"ker", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript", .msg⟩, msg100),
  (⟨"nonce", .msg⟩, .fresh 93),
  (⟨"publicKey", .msg⟩, msg93),
  (⟨"somedigestI", .msg⟩, .pub "NULL"),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i36 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [92, 59, 100])⟩
def s36 : ExecTrace := runStep transition s35 i36
private def msg101 : GTerm := .app "exp" [.pub "g", .fresh 103]
private def msg102 : GTerm := .app "pair" [.pub "NULL", .pub "NULL"]
private def msg103 : GTerm := .app "mult" [.fresh 103, .fresh 94]
private def msg104 : GTerm := .app "pair" [msg101, msg102]
private def msg105 : GTerm := .app "exp" [.pub "g", msg103]
private def msg106 : GTerm := .app "pair" [.fresh 101, msg104]
private def msg107 : GTerm := .app "hmac" [msg105, .pub "salt_o"]
private def msg108 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg106]
private def msg109 : GTerm := .app "pair" [.fresh 102, msg108]
private def msg110 : GTerm := .app "pair" [.pub "Get_Key_Exchange", msg97]
private def msg111 : GTerm := .app "pair" [.pub "1", msg109]
private def msg112 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg111]
private def msg113 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg112]
private def msg114 : GTerm := .app "union" [msg113, msg88]
private def msg115 : GTerm := .app "union" [msg82, msg114]
private def msg116 : GTerm := .app "union" [msg110, msg115]
private def msg117 : GTerm := .app "union" [msg81, msg116]
private def msg118 : GTerm := .app "union" [msg80, msg117]
private def msg119 : GTerm := .app "pair" [msg58, msg118]
private def msg120 : GTerm := .app "pair" [msg51, msg119]
private def msg121 : GTerm := .app "pair" [.pub "Key_Exchange_Resp_Signing", msg120]
private def msg122 : GTerm := .app "pair" [.pub "1", msg121]
private def msg123 : GTerm := .app "h" [msg122]
private def msg124 : GTerm := .app "sign" [msg123, .fresh 55]
private def msg125 : GTerm := .app "pair" [msg124, .pub "NULL"]
private def msg126 : GTerm := .app "pair" [msg101, msg125]
private def msg127 : GTerm := .app "pair" [.fresh 101, msg126]
private def msg128 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg127]
private def msg129 : GTerm := .app "pair" [.fresh 102, msg128]
private def msg130 : GTerm := .app "pair" [.pub "1", msg129]
private def msg131 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg130]
private def msg132 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg131]
private def msg133 : GTerm := .app "union" [msg132, msg88]
private def msg134 : GTerm := .app "union" [msg82, msg133]
private def msg135 : GTerm := .app "union" [msg110, msg134]
private def msg136 : GTerm := .app "union" [msg81, msg135]
private def msg137 : GTerm := .app "union" [msg80, msg136]
private def msg138 : GTerm := .app "pair" [msg58, msg137]
private def msg139 : GTerm := .app "pair" [msg51, msg138]
private def msg140 : GTerm := .app "h" [msg139]
private def msg141 : GTerm := .app "hkdf" [.pub "cert", msg107, msg140, .pub "resp_hs_data"]
private def msg142 : GTerm := .app "hkdf" [.pub "cert", msg141, .pub "1", .pub "finished"]
private def msg143 : GTerm := .app "hmac" [msg140, msg142]
private def msg144 : GTerm := .app "pair" [msg124, msg143]
private def msg145 : GTerm := .app "pair" [msg101, msg144]
private def msg146 : GTerm := .app "pair" [.fresh 101, msg145]
private def msg147 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg146]
private def msg148 : GTerm := .app "pair" [.fresh 102, msg147]
private def msg149 : GTerm := .app "pair" [.pub "1", msg148]
private def msg150 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg149]
def i37 : transition.Input := ⟨.isend, (msg150 : GTerm).eval sig⟩
def s37 : ExecTrace := runStep transition s36 i37
private def msg151 : GTerm := .app "union" [msg110, msg98]
private def msg152 : GTerm := .app "union" [msg81, msg151]
private def msg153 : GTerm := .app "union" [msg80, msg152]

def bs38 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"ltkR", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"K1_Transcript_HMAC", .msg⟩, msg139),
  (⟨"K1_Transcript_Sign", .msg⟩, msg122),
  (⟨"VCATrancriptI", .msg⟩, msg51),
  (⟨"digestR", .msg⟩, msg58),
  (⟨"in_finished_key", .msg⟩, msg142),
  (⟨"messageTranscript", .msg⟩, msg153),
  (⟨"respNonce", .msg⟩, .fresh 101),
  (⟨"respPublicKey", .msg⟩, msg101),
  (⟨"respSessionId", .msg⟩, .fresh 102),
  (⟨"rsp", .msg⟩, .pub "NULL"),
  (⟨"somepkR", .msg⟩, msg53),
  (⟨"version", .msg⟩, .pub "1")]
def i38 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [97, 108])⟩
def s38 : ExecTrace := runStep transition s37 i38

def bs39 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 111),
  (⟨"oid1", .fresh⟩, .fresh 6),
  (⟨"oid2", .fresh⟩, .fresh 6),
  (⟨"A1", .msg⟩, msg1),
  (⟨"A2", .msg⟩, msg1),
  (⟨"C1", .msg⟩, .pub "1"),
  (⟨"C2", .msg⟩, .pub "1"),
  (⟨"V1", .msg⟩, msg1),
  (⟨"V2", .msg⟩, msg1)]
def i39 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [9, 9])⟩
def s39 : ExecTrace := runStep transition s38 i39
private def msg154 : GTerm := .app "sid" [.fresh 95, .fresh 102]
private def msg155 : GTerm := .app "hkdf" [.pub "cert", msg107, msg140, .pub "init_hs_data"]
private def msg156 : GTerm := .app "hkdf" [.pub "cert", msg155, .pub "1", .pub "finished"]
private def msg157 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg150]
private def msg158 : GTerm := .app "union" [msg157, msg86]
private def msg159 : GTerm := .app "union" [msg110, msg158]
private def msg160 : GTerm := .app "union" [msg81, msg159]
private def msg161 : GTerm := .app "union" [msg80, msg160]

def bs40 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATrancriptI", .msg⟩, msg51),
  (⟨"bindSid", .msg⟩, msg154),
  (⟨"digest", .msg⟩, msg58),
  (⟨"f", .msg⟩, .pub "NULL"),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"handshake_secret", .msg⟩, msg107),
  (⟨"init_finished_key", .msg⟩, msg156),
  (⟨"init_handshake_secret", .msg⟩, msg155),
  (⟨"ker", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript_empty", .msg⟩, msg161),
  (⟨"resp_finished_key", .msg⟩, msg142),
  (⟨"somepkR", .msg⟩, msg53),
  (⟨"someprivKey", .msg⟩, .fresh 94),
  (⟨"version", .msg⟩, .pub "1")]
def i40 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [110])⟩
def s40 : ExecTrace := runStep transition s39 i40
private def msg162 : GTerm := .app "pair" [.pub "1", .pub "NULL"]
private def msg163 : GTerm := .app "pair" [.pub "PSK_Finish", msg162]
private def msg164 : GTerm := .app "pair" [.pub "PSK_Finish", msg163]
private def msg165 : GTerm := .app "union" [msg164, msg86]
private def msg166 : GTerm := .app "union" [msg84, msg165]
private def msg167 : GTerm := .app "union" [msg157, msg166]
private def msg168 : GTerm := .app "union" [msg82, msg167]
private def msg169 : GTerm := .app "union" [msg110, msg168]
private def msg170 : GTerm := .app "union" [msg81, msg169]
private def msg171 : GTerm := .app "union" [msg80, msg170]
private def msg172 : GTerm := .app "pair" [msg51, msg171]
private def msg173 : GTerm := .app "h" [msg172]
private def msg174 : GTerm := .app "hmac" [msg173, msg156]
private def msg175 : GTerm := .app "pair" [.pub "1", msg174]
private def msg176 : GTerm := .app "pair" [.pub "PSK_Finish", msg175]
private def msg177 : GTerm := .app "senc" [msg176, msg155]
def i41 : transition.Input := ⟨.isend, (msg177 : GTerm).eval sig⟩
def s41 : ExecTrace := runStep transition s40 i41
private def msg178 : GTerm := .app "union" [msg110, msg157]
private def msg179 : GTerm := .app "union" [msg81, msg178]
private def msg180 : GTerm := .app "union" [msg80, msg179]

def bs42 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 111),
  (⟨"kuid", .fresh⟩, .fresh 119),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"K2_Transcript_HMAC", .msg⟩, msg172),
  (⟨"VCATrancript", .msg⟩, msg51),
  (⟨"bindSid", .msg⟩, msg154),
  (⟨"digest_init", .msg⟩, .pub "NULL"),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"handshake_secret", .msg⟩, msg107),
  (⟨"in_finished_key", .msg⟩, msg156),
  (⟨"init_finished_key", .msg⟩, msg156),
  (⟨"init_handshake_secret", .msg⟩, msg155),
  (⟨"ker", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript_empty", .msg⟩, msg180),
  (⟨"resp_finished_key", .msg⟩, msg142),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i42 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [105, 113, 118])⟩
def s42 : ExecTrace := runStep transition s41 i42

def bs43 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 12)]
def i43 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [])⟩
def s43 : ExecTrace := runStep transition s4 i43

def bs44 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 17),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"rootkey", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1)]
def i44 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [9, 14])⟩
def s44 : ExecTrace := runStep transition s43 i44

def bs45 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 23),
  (⟨"oid1", .fresh⟩, .fresh 6),
  (⟨"oid2", .fresh⟩, .fresh 6),
  (⟨"A1", .msg⟩, msg1),
  (⟨"A2", .msg⟩, msg1),
  (⟨"C1", .msg⟩, .pub "1"),
  (⟨"C2", .msg⟩, .pub "1"),
  (⟨"V1", .msg⟩, msg1),
  (⟨"V2", .msg⟩, msg1)]
def i45 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [9, 9])⟩
def s45 : ExecTrace := runStep transition s44 i45
def i46 : transition.Input := ⟨.isend, (msg2 : GTerm).eval sig⟩
def s46 : ExecTrace := runStep transition s45 i46

def bs47 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 28),
  (⟨"A", .msg⟩, msg1),
  (⟨"AI", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"CI", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VI", .msg⟩, msg1)]
def i47 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs47, [9, 9, 27])⟩
def s47 : ExecTrace := runStep transition s46 i47
private def msg181 : GTerm := .app "pair" [.pub "Get_Capabilities", msg1]
def i48 : transition.Input := ⟨.isend, (msg181 : GTerm).eval sig⟩
def s48 : ExecTrace := runStep transition s47 i48

def bs49 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 28),
  (⟨"A", .msg⟩, msg1),
  (⟨"C", .msg⟩, msg0),
  (⟨"CI", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg29),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"vx", .msg⟩, .pub "1")]
def i49 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs49, [30, 33])⟩
def s49 : ExecTrace := runStep transition s48 i49
private def msg182 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg1]
def i50 : transition.Input := ⟨.isend, (msg182 : GTerm).eval sig⟩
def s50 : ExecTrace := runStep transition s49 i50
def i51 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s51 : ExecTrace := runStep transition s50 i51
private def msg183 : GTerm := .app "pair" [.pub "Get_Capabilities", msg181]
private def msg184 : GTerm := .app "union" [msg183, msg32]
private def msg185 : GTerm := .app "union" [msg37, msg184]

def bs52 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 28),
  (⟨"A", .msg⟩, msg1),
  (⟨"AI", .msg⟩, .pub "1"),
  (⟨"C", .msg⟩, msg0),
  (⟨"V", .msg⟩, msg1),
  (⟨"VCATranscript", .msg⟩, msg185),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg23),
  (⟨"vx", .msg⟩, .pub "1")]
def i52 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs52, [35, 38, 40])⟩
def s52 : ExecTrace := runStep transition s51 i52
private def msg186 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg182]
private def msg187 : GTerm := .app "union" [msg186, msg26]
private def msg188 : GTerm := .app "union" [msg14, msg187]
private def msg189 : GTerm := .app "union" [msg183, msg188]
private def msg190 : GTerm := .app "union" [msg37, msg189]
private def msg191 : GTerm := .app "union" [msg46, msg190]

def bs53 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 44),
  (⟨"tidR", .fresh⟩, .fresh 28),
  (⟨"AR", .msg⟩, msg1),
  (⟨"CR", .msg⟩, msg0),
  (⟨"VCATranscriptR", .msg⟩, msg191),
  (⟨"VR", .msg⟩, msg1),
  (⟨"axR", .msg⟩, .pub "1"),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscriptR", .msg⟩, msg23),
  (⟨"pubKI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i53 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs53, [42])⟩
def s53 : ExecTrace := runStep transition s52 i53
private def msg192 : GTerm := .app "pair" [.pub "1", .pub "g"]
private def msg193 : GTerm := .app "pair" [.pub "1", msg192]
private def msg194 : GTerm := .app "pair" [.pub "1", msg193]
private def msg195 : GTerm := .app "pair" [.pub "Get_Key_Exchange", msg194]
def i54 : transition.Input := ⟨.isend, (msg195 : GTerm).eval sig⟩
def s54 : ExecTrace := runStep transition s53 i54
private def msg196 : GTerm := .app "pk" [.fresh 17]
private def msg197 : GTerm := .app "pair" [.fresh 6, msg196]
private def msg198 : GTerm := .app "sign" [msg197, .fresh 12]

def bs55 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltkR", .fresh⟩, .fresh 17),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"respNonce", .fresh⟩, .fresh 50),
  (⟨"respPrivKey", .fresh⟩, .fresh 52),
  (⟨"respSessionId", .fresh⟩, .fresh 51),
  (⟨"sid", .fresh⟩, .fresh 44),
  (⟨"tidR", .fresh⟩, .fresh 28),
  (⟨"VCATrancript", .msg⟩, msg191),
  (⟨"certR", .msg⟩, msg198),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"initSessionId", .msg⟩, .pub "1"),
  (⟨"ker", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript", .msg⟩, msg100),
  (⟨"nonce", .msg⟩, .pub "1"),
  (⟨"publicKey", .msg⟩, .pub "g"),
  (⟨"somedigestI", .msg⟩, .pub "NULL"),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i55 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs55, [47, 21, 49])⟩
def s55 : ExecTrace := runStep transition s54 i55
private def msg199 : GTerm := .app "exp" [.pub "g", .fresh 52]
private def msg200 : GTerm := .app "pair" [msg199, msg102]
private def msg201 : GTerm := .app "hmac" [msg199, .pub "salt_o"]
private def msg202 : GTerm := .app "pair" [.fresh 50, msg200]
private def msg203 : GTerm := .app "h" [msg198]
private def msg204 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg202]
private def msg205 : GTerm := .app "pair" [.pub "Get_Key_Exchange", msg195]
private def msg206 : GTerm := .app "pair" [.fresh 51, msg204]
private def msg207 : GTerm := .app "pair" [.pub "1", msg206]
private def msg208 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg207]
private def msg209 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg208]
private def msg210 : GTerm := .app "union" [msg209, msg88]
private def msg211 : GTerm := .app "union" [msg82, msg210]
private def msg212 : GTerm := .app "union" [msg205, msg211]
private def msg213 : GTerm := .app "union" [msg81, msg212]
private def msg214 : GTerm := .app "union" [msg80, msg213]
private def msg215 : GTerm := .app "pair" [msg203, msg214]
private def msg216 : GTerm := .app "pair" [msg191, msg215]
private def msg217 : GTerm := .app "pair" [.pub "Key_Exchange_Resp_Signing", msg216]
private def msg218 : GTerm := .app "pair" [.pub "1", msg217]
private def msg219 : GTerm := .app "h" [msg218]
private def msg220 : GTerm := .app "sign" [msg219, .fresh 17]
private def msg221 : GTerm := .app "pair" [msg220, .pub "NULL"]
private def msg222 : GTerm := .app "pair" [msg199, msg221]
private def msg223 : GTerm := .app "pair" [.fresh 50, msg222]
private def msg224 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg223]
private def msg225 : GTerm := .app "pair" [.fresh 51, msg224]
private def msg226 : GTerm := .app "pair" [.pub "1", msg225]
private def msg227 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg226]
private def msg228 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg227]
private def msg229 : GTerm := .app "union" [msg228, msg88]
private def msg230 : GTerm := .app "union" [msg82, msg229]
private def msg231 : GTerm := .app "union" [msg205, msg230]
private def msg232 : GTerm := .app "union" [msg81, msg231]
private def msg233 : GTerm := .app "union" [msg80, msg232]
private def msg234 : GTerm := .app "pair" [msg203, msg233]
private def msg235 : GTerm := .app "pair" [msg191, msg234]
private def msg236 : GTerm := .app "h" [msg235]
private def msg237 : GTerm := .app "hkdf" [.pub "cert", msg201, msg236, .pub "resp_hs_data"]
private def msg238 : GTerm := .app "hkdf" [.pub "cert", msg201, msg236, .pub "init_hs_data"]
private def msg239 : GTerm := .app "hkdf" [.pub "cert", msg237, .pub "1", .pub "finished"]
private def msg240 : GTerm := .app "hkdf" [.pub "cert", msg238, .pub "1", .pub "finished"]
private def msg241 : GTerm := .app "hmac" [msg236, msg239]
private def msg242 : GTerm := .app "pair" [msg220, msg241]
private def msg243 : GTerm := .app "pair" [msg199, msg242]
private def msg244 : GTerm := .app "pair" [.fresh 50, msg243]
private def msg245 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg244]
private def msg246 : GTerm := .app "pair" [.fresh 51, msg245]
private def msg247 : GTerm := .app "pair" [.pub "1", msg246]
private def msg248 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg247]
private def msg249 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg248]
private def msg250 : GTerm := .app "union" [msg249, msg166]
private def msg251 : GTerm := .app "union" [msg82, msg250]
private def msg252 : GTerm := .app "union" [msg205, msg251]
private def msg253 : GTerm := .app "union" [msg81, msg252]
private def msg254 : GTerm := .app "union" [msg80, msg253]
private def msg255 : GTerm := .app "pair" [msg191, msg254]
private def msg256 : GTerm := .app "h" [msg255]
private def msg257 : GTerm := .app "hmac" [msg256, msg240]
private def msg258 : GTerm := .app "pair" [.pub "1", msg257]
private def msg259 : GTerm := .app "pair" [.pub "PSK_Finish", msg258]
private def msg260 : GTerm := .app "senc" [msg259, msg238]
def i56 : transition.Input := ⟨.isend, (msg260 : GTerm).eval sig⟩
def s56 : ExecTrace := runStep transition s55 i56
private def msg261 : GTerm := .app "sid" [.pub "1", .fresh 51]
private def msg262 : GTerm := .app "union" [msg205, msg249]
private def msg263 : GTerm := .app "union" [msg81, msg262]
private def msg264 : GTerm := .app "union" [msg80, msg263]

def bs57 : TamarinDyLean.Replay.Bindings :=
  [(⟨"key", .fresh⟩, .fresh 23),
  (⟨"kuid", .fresh⟩, .fresh 58),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 44),
  (⟨"tidR", .fresh⟩, .fresh 28),
  (⟨"K2_Transcript_HMAC", .msg⟩, msg255),
  (⟨"VCATrancript", .msg⟩, msg191),
  (⟨"bindSid", .msg⟩, msg261),
  (⟨"digest_init", .msg⟩, .pub "NULL"),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"handshake_secret", .msg⟩, msg201),
  (⟨"in_finished_key", .msg⟩, msg240),
  (⟨"init_finished_key", .msg⟩, msg240),
  (⟨"init_handshake_secret", .msg⟩, msg238),
  (⟨"ker", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript_empty", .msg⟩, msg264),
  (⟨"resp_finished_key", .msg⟩, msg239),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i57 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs57, [54, 25, 57])⟩
def s57 : ExecTrace := runStep transition s56 i57

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "union" [.pub "1", .pub "PSK"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig composition_spdm.createDevice.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig composition_spdm.I_Version_FirstRequest.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 15) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig composition_spdm.R_Version_FirstResponse.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 21) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.pub "1") _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig composition_spdm.I_Capabilities_Request.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 28) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig composition_spdm.R_Capabilities_Response.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 33) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig composition_spdm.I_Algorithms_Request.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 38) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.pub "1") _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig composition_spdm.R_Algorithms_Response.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 45) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig composition_spdm.I_Algorithms_ProcessResponse.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig composition_spdm.CreateRootCert.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig composition_spdm.A_getCertHonest.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig composition_spdm.I_Digest_Request.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.sent 63) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig composition_spdm.R_Digest_Response.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 68) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig composition_spdm.I_Digest_ReceiveUnknownDigest.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig composition_spdm.I_Certificate_Request.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.sent 75) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig composition_spdm.R_Certificate_Response.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.sent 80) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig composition_spdm.I_Certificate_ProcessAndVerify.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig composition_spdm.I_Spawn_new_Session.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig composition_spdm.R_Spawn_new_Session.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig composition_spdm.I_KE_Request.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.sent 98) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig composition_spdm.R_KE_Response.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (Deriv.sound sig s36 (.sent 106) _ (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig composition_spdm.I_KE_ProcessAndVerify.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig composition_spdm.sharePSK.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig composition_spdm.I_PSK_Finish.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (Deriv.sound sig s40 (.sent 116) _ (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig composition_spdm.R_FinishPSK_Response.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r4 i43 (TamarinDyLean.Replay.wf sig composition_spdm.CreateRootCert.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig composition_spdm.A_getCertHonest.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig composition_spdm.sharePSK.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (Deriv.sound sig s45 (.app "pair" [.pub "Get_Version", .pub "1"]) _ (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (TamarinDyLean.Replay.wf sig composition_spdm.R_Version_FirstResponse.deep bs47 (by native_decide) (by native_decide))
theorem r48 : s48.Reachable transition := reachable_step r47 i48 (Deriv.sound sig s47 (.app "pair" [.pub "Get_Capabilities", .app "pair" [.pub "1", .pub "1"]]) _ (by native_decide))
theorem r49 : s49.Reachable transition := reachable_step r48 i49 (TamarinDyLean.Replay.wf sig composition_spdm.R_Capabilities_Response.deep bs49 (by native_decide) (by native_decide))
theorem r50 : s50.Reachable transition := reachable_step r49 i50 (Deriv.sound sig s49 (.app "pair" [.pub "Negotiate_Algorithms", .app "pair" [.pub "1", .pub "1"]]) _ (by native_decide))
theorem r51 : s51.Reachable transition := reachable_step r50 i51 (Deriv.sound sig s50 (.pub "1") _ (by native_decide))
theorem r52 : s52.Reachable transition := reachable_step r51 i52 (TamarinDyLean.Replay.wf sig composition_spdm.R_Algorithms_Response.deep bs52 (by native_decide) (by native_decide))
theorem r53 : s53.Reachable transition := reachable_step r52 i53 (TamarinDyLean.Replay.wf sig composition_spdm.R_Spawn_new_Session.deep bs53 (by native_decide) (by native_decide))
theorem r54 : s54.Reachable transition := reachable_step r53 i54 (Deriv.sound sig s53 (.app "pair" [.pub "Get_Key_Exchange", .app "pair" [.pub "1", .app "pair" [.pub "1", .app "pair" [.pub "1", .pub "g"]]]]) _ (by native_decide))
theorem r55 : s55.Reachable transition := reachable_step r54 i55 (TamarinDyLean.Replay.wf sig composition_spdm.R_KE_Response.deep bs55 (by native_decide) (by native_decide))
private def recipe0 : Deriv := .app "fst" [.sent 36]
private def recipe1 : Deriv := .app "fst" [.sent 43]
private def recipe2 : Deriv := .app "fst" [.sent 31]
private def recipe3 : Deriv := .app "snd" [.sent 31]
private def recipe4 : Deriv := .app "fst" [.sent 55]
private def recipe5 : Deriv := .app "pair" [.pub "Finish", .pub "NULL"]
private def recipe6 : Deriv := .app "pair" [.pub "Finish_Rsp", .pub "NULL"]
private def recipe7 : Deriv := .app "pair" [.pub "Get_PSK_Exchange", .pub "NULL"]
private def recipe8 : Deriv := .app "pair" [.pub "PSK_Exchange_Resp", .pub "NULL"]
private def recipe9 : Deriv := .app "pair" [.pub "1", .pub "NULL"]
private def recipe10 : Deriv := .app "pair" [.pub "PSK_Finish_Rsp", .pub "NULL"]
private def recipe11 : Deriv := .app "snd" [.sent 55]
private def recipe12 : Deriv := .app "snd" [.sent 22]
private def recipe13 : Deriv := .app "pair" [.pub "PSK_Finish", .pub "NULL"]
private def recipe14 : Deriv := .app "pair" [recipe0, .sent 36]
private def recipe15 : Deriv := .app "pair" [recipe1, .sent 43]
private def recipe16 : Deriv := .app "pair" [recipe2, .sent 31]
private def recipe17 : Deriv := .app "pair" [.pub "Get_Capabilities", recipe3]
private def recipe18 : Deriv := .app "fst" [recipe3]
private def recipe19 : Deriv := .app "pair" [.pub "Negotiate_Algorithms", recipe3]
private def recipe20 : Deriv := .app "pair" [recipe4, .sent 55]
private def recipe21 : Deriv := .app "pair" [.pub "PSK_Finish", recipe9]
private def recipe22 : Deriv := .app "snd" [recipe11]
private def recipe23 : Deriv := .app "h" [recipe12]
private def recipe24 : Deriv := .app "union" [recipe13, recipe10]
private def recipe25 : Deriv := .app "pair" [.pub "Get_Capabilities", recipe17]
private def recipe26 : Deriv := .app "pair" [.pub "Get_Version", recipe18]
private def recipe27 : Deriv := .app "pair" [.pub "Negotiate_Algorithms", recipe19]
private def recipe28 : Deriv := .app "pair" [recipe18, .pub "g"]
private def recipe29 : Deriv := .app "pair" [.pub "PSK_Finish", recipe21]
private def recipe30 : Deriv := .app "snd" [recipe22]
private def recipe31 : Deriv := .app "fst" [recipe22]
private def recipe32 : Deriv := .app "union" [recipe8, recipe24]
private def recipe33 : Deriv := .app "pair" [.pub "Get_Version", recipe26]
private def recipe34 : Deriv := .app "pair" [recipe18, recipe28]
private def recipe35 : Deriv := .app "union" [recipe29, recipe10]
private def recipe36 : Deriv := .app "snd" [recipe30]
private def recipe37 : Deriv := .app "fst" [recipe30]
private def recipe38 : Deriv := .app "union" [recipe7, recipe32]
private def recipe39 : Deriv := .app "union" [recipe33, recipe27]
private def recipe40 : Deriv := .app "pair" [recipe18, recipe34]
private def recipe41 : Deriv := .app "union" [recipe8, recipe35]
private def recipe42 : Deriv := .app "snd" [recipe36]
private def recipe43 : Deriv := .app "fst" [recipe36]
private def recipe44 : Deriv := .app "union" [recipe25, recipe39]
private def recipe45 : Deriv := .app "pair" [.pub "Get_Key_Exchange", recipe40]
private def recipe46 : Deriv := .app "union" [recipe7, recipe41]
private def recipe47 : Deriv := .app "fst" [recipe42]
private def recipe48 : Deriv := .app "snd" [recipe42]
private def recipe49 : Deriv := .app "union" [recipe16, recipe44]
private def recipe50 : Deriv := .app "pair" [.pub "Get_Key_Exchange", recipe45]
private def recipe51 : Deriv := .app "hmac" [recipe47, .pub "salt_o"]
private def recipe52 : Deriv := .app "fst" [recipe48]
private def recipe53 : Deriv := .app "union" [recipe15, recipe49]
private def recipe54 : Deriv := .app "union" [recipe50, recipe46]
private def recipe55 : Deriv := .app "pair" [recipe52, .pub "NULL"]
private def recipe56 : Deriv := .app "union" [recipe50, recipe38]
private def recipe57 : Deriv := .app "union" [recipe14, recipe53]
private def recipe58 : Deriv := .app "union" [recipe6, recipe54]
private def recipe59 : Deriv := .app "pair" [recipe47, recipe55]
private def recipe60 : Deriv := .app "union" [recipe6, recipe56]
private def recipe61 : Deriv := .app "union" [recipe5, recipe58]
private def recipe62 : Deriv := .app "pair" [recipe43, recipe59]
private def recipe63 : Deriv := .app "union" [recipe5, recipe60]
private def recipe64 : Deriv := .app "union" [recipe20, recipe61]
private def recipe65 : Deriv := .app "pair" [recipe37, recipe62]
private def recipe66 : Deriv := .app "pair" [recipe57, recipe64]
private def recipe67 : Deriv := .app "pair" [recipe31, recipe65]
private def recipe68 : Deriv := .app "h" [recipe66]
private def recipe69 : Deriv := .app "pair" [recipe18, recipe67]
private def recipe70 : Deriv := .app "pair" [recipe4, recipe69]
private def recipe71 : Deriv := .app "pair" [recipe4, recipe70]
private def recipe72 : Deriv := .app "union" [recipe71, recipe63]
private def recipe73 : Deriv := .app "pair" [recipe23, recipe72]
private def recipe74 : Deriv := .app "pair" [recipe57, recipe73]
private def recipe75 : Deriv := .app "h" [recipe74]
private def recipe76 : Deriv := .app "hkdf" [.pub "cert", recipe51, recipe75, .pub "init_hs_data"]
private def recipe77 : Deriv := .app "hkdf" [.pub "cert", recipe76, recipe18, .pub "finished"]
private def recipe78 : Deriv := .app "hmac" [recipe68, recipe77]
private def recipe79 : Deriv := .app "pair" [.pub "1", recipe78]
private def recipe80 : Deriv := .app "pair" [.pub "PSK_Finish", recipe79]
private def recipe81 : Deriv := .app "senc" [recipe80, recipe76]
theorem r56 : s56.Reachable transition := reachable_step r55 i56 (Deriv.sound sig s55 (recipe81) _ (by native_decide))
theorem r57 : s57.Reachable transition := reachable_step r56 i57 (TamarinDyLean.Replay.wf sig composition_spdm.R_FinishPSK_Response.deep bs57 (by native_decide) (by native_decide))
#tamarin_model_correspondence

namespace At42
theorem reachable : s42.Reachable transition := r42
theorem linear : Linear TamarinDyLean.DFact s42 := linear_of_nodup s42 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s42 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem Attack_Responder_Requester_Mode_Switch.proof : composition_spdm.Attack_Responder_Requester_Mode_Switch :=
  (semantics_iff composition_spdm.Attack_Responder_Requester_Mode_Switch.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s42, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s42) (by native_decide)⟩
end At42

namespace At57
theorem reachable : s57.Reachable transition := r57
theorem linear : Linear TamarinDyLean.DFact s57 := linear_of_nodup s57 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s57 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem Attack_Session_Mode_Switch.proof : composition_spdm.Attack_Session_Mode_Switch :=
  (semantics_iff composition_spdm.Attack_Session_Mode_Switch.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s57, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s57) (by native_decide)⟩
end At57
end composition_spdm.Replay
