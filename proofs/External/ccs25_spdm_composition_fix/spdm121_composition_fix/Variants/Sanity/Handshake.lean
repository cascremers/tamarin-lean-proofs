import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.Sanity.Theory
import TamarinDyLean.Replay.Semantics

/- One device fills both roles using the same options. The first 38 steps
obtain its certificate and complete the key exchange. The trace forks
at s38 for ordinary finish (s43) and mutual authentication (s56).
At step 49 the requester sent a certificate with the Certificate tag,
but the responder expects the Digest tag. The network rewraps the
payload using snd and pair, as checked by the derivation in r49. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

#tamarin_dylean composition_spdm_fix_sanity.deep as composition_spdm_fix_sanity.Replay
namespace composition_spdm_fix_sanity.Replay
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
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"AR", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"CR", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VR", .msg⟩, msg0)]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 9])⟩
def s5 : ExecTrace := runStep transition s4 i5
private def msg1 : GTerm := .app "pair" [.pub "Get_Version", .pub "1"]
def i6 : transition.Input := ⟨.isend, (msg1 : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6

def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg0),
  (⟨"AI", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"CI", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VI", .msg⟩, msg0)]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9, 9, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7
private def msg2 : GTerm := .app "pair" [.pub "Version", msg0]
def i8 : transition.Input := ⟨.isend, (msg2 : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
private def msg3 : GTerm := .app "pair" [.pub "Algorithms", .pub "NULL"]
private def msg4 : GTerm := .app "pair" [.pub "Capabilities", .pub "NULL"]
private def msg5 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", .pub "NULL"]
private def msg6 : GTerm := .app "pair" [.pub "Certificate", .pub "NULL"]
private def msg7 : GTerm := .app "pair" [.pub "Challenge", .pub "NULL"]
private def msg8 : GTerm := .app "pair" [.pub "Digest", .pub "NULL"]
private def msg9 : GTerm := .app "pair" [.pub "Get_Certificate", .pub "NULL"]
private def msg10 : GTerm := .app "pair" [.pub "Get_Challenge", .pub "NULL"]
private def msg11 : GTerm := .app "pair" [.pub "Get_Digest", .pub "NULL"]
private def msg12 : GTerm := .app "pair" [.pub "Get_Measurement", .pub "NULL"]
private def msg13 : GTerm := .app "pair" [.pub "Get_Version", msg1]
private def msg14 : GTerm := .app "union" [msg11, msg12]
private def msg15 : GTerm := .app "union" [msg13, msg5]
private def msg16 : GTerm := .app "union" [msg10, msg14]
private def msg17 : GTerm := .app "union" [msg4, msg15]
private def msg18 : GTerm := .app "union" [msg9, msg16]
private def msg19 : GTerm := .app "union" [msg3, msg17]
private def msg20 : GTerm := .app "union" [msg8, msg18]
private def msg21 : GTerm := .app "union" [msg7, msg20]
private def msg22 : GTerm := .app "union" [msg6, msg21]

def bs10 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg19),
  (⟨"VR", .msg⟩, msg0),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"trash1", .msg⟩, .pub "NULL"),
  (⟨"trash2", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i10 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [14, 23, 25])⟩
def s10 : ExecTrace := runStep transition s9 i10
private def msg23 : GTerm := .app "pair" [.pub "Get_Capabilities", msg0]
def i11 : transition.Input := ⟨.isend, (msg23 : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
private def msg24 : GTerm := .app "pair" [.pub "Version", msg2]
private def msg25 : GTerm := .app "union" [msg5, msg24]
private def msg26 : GTerm := .app "union" [msg13, msg25]
private def msg27 : GTerm := .app "union" [msg3, msg26]

def bs12 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"CI", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg27),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"vx", .msg⟩, .pub "1")]
def i12 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [20, 30])⟩
def s12 : ExecTrace := runStep transition s11 i12
private def msg28 : GTerm := .app "pair" [.pub "Capabilities", msg0]
def i13 : transition.Input := ⟨.isend, (msg28 : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
private def msg29 : GTerm := .app "pair" [.pub "Get_Capabilities", msg23]
private def msg30 : GTerm := .app "union" [msg13, msg24]
private def msg31 : GTerm := .app "union" [msg29, msg30]
private def msg32 : GTerm := .app "union" [msg3, msg31]

def bs14 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"CR", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg32),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"vx", .msg⟩, .pub "1")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [27, 35])⟩
def s14 : ExecTrace := runStep transition s13 i14
private def msg33 : GTerm := .app "pair" [.pub "1", msg0]
private def msg34 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg33]
def i15 : transition.Input := ⟨.isend, (msg34 : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
private def msg35 : GTerm := .app "pair" [.pub "Capabilities", msg28]
private def msg36 : GTerm := .app "union" [msg35, msg31]

def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg0),
  (⟨"AI", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg36),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg22),
  (⟨"vx", .msg⟩, .pub "1")]
def i17 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [32, 40, 42])⟩
def s17 : ExecTrace := runStep transition s16 i17
private def msg37 : GTerm := .app "pair" [.pub "Algorithms", msg0]
def i18 : transition.Input := ⟨.isend, (msg37 : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
private def msg38 : GTerm := .app "pair" [.pub "Negotiate_Algorithms", msg34]
private def msg39 : GTerm := .app "union" [msg38, msg24]
private def msg40 : GTerm := .app "union" [msg13, msg39]
private def msg41 : GTerm := .app "union" [msg29, msg40]
private def msg42 : GTerm := .app "union" [msg35, msg41]

def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg42),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"optionsTranscript", .msg⟩, msg22),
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
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0)]
def i21 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [9, 52])⟩
def s21 : ExecTrace := runStep transition s20 i21
private def msg43 : GTerm := .app "union" [msg10, msg12]
private def msg44 : GTerm := .app "pair" [.pub "Algorithms", msg37]
private def msg45 : GTerm := .app "union" [msg9, msg43]
private def msg46 : GTerm := .app "union" [msg8, msg45]
private def msg47 : GTerm := .app "union" [msg7, msg46]
private def msg48 : GTerm := .app "union" [msg6, msg47]
private def msg49 : GTerm := .app "union" [msg44, msg42]

def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, .pub "NULL"),
  (⟨"getdig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg48),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i22 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [49])⟩
def s22 : ExecTrace := runStep transition s21 i22
private def msg50 : GTerm := .app "pair" [.pub "Get_Digest", .pub "1"]
def i23 : transition.Input := ⟨.isend, (msg50 : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
private def msg51 : GTerm := .app "pk" [.fresh 55]
private def msg52 : GTerm := .app "pair" [.fresh 6, msg51]
private def msg53 : GTerm := .app "sign" [msg52, .fresh 50]
private def msg54 : GTerm := .app "union" [msg7, msg45]
private def msg55 : GTerm := .app "union" [msg6, msg54]

def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"cert", .msg⟩, msg53),
  (⟨"dig", .msg⟩, .pub "NULL"),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"getdig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg55),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i24 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [44, 59, 65])⟩
def s24 : ExecTrace := runStep transition s23 i24
private def msg56 : GTerm := .app "h" [msg53]
private def msg57 : GTerm := .app "pair" [.pub "1", msg56]
private def msg58 : GTerm := .app "pair" [.pub "Digest", msg57]
def i25 : transition.Input := ⟨.isend, (msg58 : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
private def msg59 : GTerm := .app "pair" [.pub "Get_Digest", msg50]
private def msg60 : GTerm := .app "union" [msg59, msg12]
private def msg61 : GTerm := .app "union" [msg10, msg60]
private def msg62 : GTerm := .app "union" [msg9, msg61]
private def msg63 : GTerm := .app "union" [msg7, msg62]
private def msg64 : GTerm := .app "union" [msg6, msg63]

def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"anyDigest", .msg⟩, .pub "NULL"),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"dig", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg64),
  (⟨"somecert", .msg⟩, msg53),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i26 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [62, 70])⟩
def s26 : ExecTrace := runStep transition s25 i26
private def msg65 : GTerm := .app "pair" [.pub "Digest", msg58]
private def msg66 : GTerm := .app "union" [msg65, msg61]
private def msg67 : GTerm := .app "union" [msg7, msg66]
private def msg68 : GTerm := .app "union" [msg6, msg67]

def bs27 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg56),
  (⟨"getcert", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg68),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i27 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [72])⟩
def s27 : ExecTrace := runStep transition s26 i27
private def msg69 : GTerm := .app "pair" [.pub "Get_Certificate", .pub "1"]
def i28 : transition.Input := ⟨.isend, (msg69 : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28

def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"tid", .fresh⟩, .fresh 18),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"cert", .msg⟩, msg53),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"getcert", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscript", .msg⟩, msg67),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"tcert", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i29 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [67, 77, 59])⟩
def s29 : ExecTrace := runStep transition s28 i29
private def msg70 : GTerm := .app "pair" [.pub "1", msg53]
private def msg71 : GTerm := .app "pair" [.pub "Certificate", msg70]
def i30 : transition.Input := ⟨.isend, (msg71 : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
private def msg72 : GTerm := .app "pair" [.pub "Get_Certificate", msg69]
private def msg73 : GTerm := .app "union" [msg72, msg61]
private def msg74 : GTerm := .app "union" [msg65, msg73]
private def msg75 : GTerm := .app "union" [msg7, msg74]

def bs31 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 55),
  (⟨"oid", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"rootkey", .fresh⟩, .fresh 50),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"A", .msg⟩, msg0),
  (⟨"C", .msg⟩, .pub "1"),
  (⟨"V", .msg⟩, msg0),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"ax", .msg⟩, .pub "1"),
  (⟨"digest", .msg⟩, msg56),
  (⟨"optionsTranscript", .msg⟩, msg75),
  (⟨"somepkR", .msg⟩, .pub "NULL"),
  (⟨"tcert", .msg⟩, .pub "NULL"),
  (⟨"vx", .msg⟩, .pub "1")]
def i31 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [74, 52, 82])⟩
def s31 : ExecTrace := runStep transition s30 i31
private def msg76 : GTerm := .app "pair" [.pub "Certificate", msg71]
private def msg77 : GTerm := .app "union" [msg76, msg75]

def bs32 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tidI", .fresh⟩, .fresh 12),
  (⟨"AI", .msg⟩, msg0),
  (⟨"CI", .msg⟩, .pub "1"),
  (⟨"VCATranscriptI", .msg⟩, msg49),
  (⟨"VI", .msg⟩, msg0),
  (⟨"axI", .msg⟩, .pub "1"),
  (⟨"digestR", .msg⟩, msg56),
  (⟨"optionsTranscriptI", .msg⟩, msg77),
  (⟨"somePKR", .msg⟩, msg51),
  (⟨"version", .msg⟩, .pub "1")]
def i32 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [84])⟩
def s32 : ExecTrace := runStep transition s31 i32

def bs33 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"AR", .msg⟩, msg0),
  (⟨"CR", .msg⟩, .pub "1"),
  (⟨"VCATranscriptR", .msg⟩, msg49),
  (⟨"VR", .msg⟩, msg0),
  (⟨"axR", .msg⟩, .pub "1"),
  (⟨"digestI", .msg⟩, .pub "NULL"),
  (⟨"optionsTranscriptR", .msg⟩, msg77),
  (⟨"pubKI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i33 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [79])⟩
def s33 : ExecTrace := runStep transition s32 i33
private def msg78 : GTerm := .app "pair" [.pub "Finish", .pub "NULL"]
private def msg79 : GTerm := .app "pair" [.pub "Finish_Rsp", .pub "NULL"]
private def msg80 : GTerm := .app "pair" [.pub "Get_PSK_Exchange", .pub "NULL"]
private def msg81 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", .pub "NULL"]
private def msg82 : GTerm := .app "pair" [.pub "PSK_Exchange_Resp", .pub "NULL"]
private def msg83 : GTerm := .app "pair" [.pub "PSK_Finish", .pub "NULL"]
private def msg84 : GTerm := .app "pair" [.pub "PSK_Finish_Rsp", .pub "NULL"]
private def msg85 : GTerm := .app "union" [msg83, msg84]
private def msg86 : GTerm := .app "union" [msg82, msg85]
private def msg87 : GTerm := .app "union" [msg81, msg86]
private def msg88 : GTerm := .app "union" [msg80, msg87]
private def msg89 : GTerm := .app "union" [msg79, msg88]
private def msg90 : GTerm := .app "union" [msg78, msg89]

def bs34 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"newPrivKey", .fresh⟩, .fresh 94),
  (⟨"nonce", .fresh⟩, .fresh 93),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATrancriptI", .msg⟩, msg49),
  (⟨"digestR", .msg⟩, msg56),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript", .msg⟩, msg90),
  (⟨"pkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i34 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [88])⟩
def s34 : ExecTrace := runStep transition s33 i34
private def msg91 : GTerm := .app "exp" [.pub "g", .fresh 94]
private def msg92 : GTerm := .app "pair" [.fresh 93, msg91]
private def msg93 : GTerm := .app "pair" [.fresh 95, msg92]
private def msg94 : GTerm := .app "pair" [.pub "1", msg93]
private def msg95 : GTerm := .app "pair" [.pub "Get_Key_Exchange", msg94]
def i35 : transition.Input := ⟨.isend, (msg95 : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
private def msg96 : GTerm := .app "union" [msg80, msg86]
private def msg97 : GTerm := .app "union" [msg79, msg96]
private def msg98 : GTerm := .app "union" [msg78, msg97]

def bs36 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltkR", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"respNonce", .fresh⟩, .fresh 101),
  (⟨"respPrivKey", .fresh⟩, .fresh 103),
  (⟨"respSessionId", .fresh⟩, .fresh 102),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"VCATrancript", .msg⟩, msg49),
  (⟨"certR", .msg⟩, msg53),
  (⟨"gke", .msg⟩, .pub "NULL"),
  (⟨"initSessionId", .msg⟩, .fresh 95),
  (⟨"ker", .msg⟩, .pub "NULL"),
  (⟨"messageTranscript", .msg⟩, msg98),
  (⟨"nonce", .msg⟩, .fresh 93),
  (⟨"publicKey", .msg⟩, msg91),
  (⟨"somedigestI", .msg⟩, .pub "NULL"),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"version", .msg⟩, .pub "1")]
def i36 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [92, 59, 100])⟩
def s36 : ExecTrace := runStep transition s35 i36
private def msg99 : GTerm := .app "exp" [.pub "g", .fresh 103]
private def msg100 : GTerm := .app "pair" [.pub "NULL", .pub "NULL"]
private def msg101 : GTerm := .app "mult" [.fresh 103, .fresh 94]
private def msg102 : GTerm := .app "pair" [msg99, msg100]
private def msg103 : GTerm := .app "exp" [.pub "g", msg101]
private def msg104 : GTerm := .app "pair" [.fresh 101, msg102]
private def msg105 : GTerm := .app "hmac" [msg103, .pub "salt_o"]
private def msg106 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg104]
private def msg107 : GTerm := .app "pair" [.fresh 102, msg106]
private def msg108 : GTerm := .app "pair" [.pub "Get_Key_Exchange", msg95]
private def msg109 : GTerm := .app "pair" [.pub "1", msg107]
private def msg110 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg109]
private def msg111 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg110]
private def msg112 : GTerm := .app "union" [msg111, msg86]
private def msg113 : GTerm := .app "union" [msg80, msg112]
private def msg114 : GTerm := .app "union" [msg108, msg113]
private def msg115 : GTerm := .app "union" [msg79, msg114]
private def msg116 : GTerm := .app "union" [msg78, msg115]
private def msg117 : GTerm := .app "pair" [msg56, msg116]
private def msg118 : GTerm := .app "pair" [msg49, msg117]
private def msg119 : GTerm := .app "pair" [.pub "Key_Exchange_Resp_Signing", msg118]
private def msg120 : GTerm := .app "pair" [.pub "1", msg119]
private def msg121 : GTerm := .app "h" [msg120]
private def msg122 : GTerm := .app "sign" [msg121, .fresh 55]
private def msg123 : GTerm := .app "pair" [msg122, .pub "NULL"]
private def msg124 : GTerm := .app "pair" [msg99, msg123]
private def msg125 : GTerm := .app "pair" [.fresh 101, msg124]
private def msg126 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg125]
private def msg127 : GTerm := .app "pair" [.fresh 102, msg126]
private def msg128 : GTerm := .app "pair" [.pub "1", msg127]
private def msg129 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg128]
private def msg130 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg129]
private def msg131 : GTerm := .app "union" [msg130, msg86]
private def msg132 : GTerm := .app "union" [msg80, msg131]
private def msg133 : GTerm := .app "union" [msg108, msg132]
private def msg134 : GTerm := .app "union" [msg79, msg133]
private def msg135 : GTerm := .app "union" [msg78, msg134]
private def msg136 : GTerm := .app "pair" [msg56, msg135]
private def msg137 : GTerm := .app "pair" [msg49, msg136]
private def msg138 : GTerm := .app "h" [msg137]
private def msg139 : GTerm := .app "hkdf" [.pub "cert", msg105, msg138, .pub "resp_hs_data"]
private def msg140 : GTerm := .app "hkdf" [.pub "cert", msg139, .pub "1", .pub "finished"]
private def msg141 : GTerm := .app "hmac" [msg138, msg140]
private def msg142 : GTerm := .app "pair" [msg122, msg141]
private def msg143 : GTerm := .app "pair" [msg99, msg142]
private def msg144 : GTerm := .app "pair" [.fresh 101, msg143]
private def msg145 : GTerm := .app "pair" [.pub "No_Mutual_auth", msg144]
private def msg146 : GTerm := .app "pair" [.fresh 102, msg145]
private def msg147 : GTerm := .app "pair" [.pub "1", msg146]
private def msg148 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg147]
def i37 : transition.Input := ⟨.isend, (msg148 : GTerm).eval sig⟩
def s37 : ExecTrace := runStep transition s36 i37
private def msg149 : GTerm := .app "union" [msg108, msg96]
private def msg150 : GTerm := .app "union" [msg79, msg149]
private def msg151 : GTerm := .app "union" [msg78, msg150]

def bs38 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"ltkR", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"K1_Transcript_HMAC", .msg⟩, msg137),
  (⟨"K1_Transcript_Sign", .msg⟩, msg120),
  (⟨"VCATrancriptI", .msg⟩, msg49),
  (⟨"digestR", .msg⟩, msg56),
  (⟨"in_finished_key", .msg⟩, msg140),
  (⟨"messageTranscript", .msg⟩, msg151),
  (⟨"respNonce", .msg⟩, .fresh 101),
  (⟨"respPublicKey", .msg⟩, msg99),
  (⟨"respSessionId", .msg⟩, .fresh 102),
  (⟨"rsp", .msg⟩, .pub "NULL"),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i38 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [97, 108])⟩
def s38 : ExecTrace := runStep transition s37 i38
private def msg152 : GTerm := .app "sid" [.fresh 95, .fresh 102]
private def msg153 : GTerm := .app "hkdf" [.pub "cert", msg105, msg138, .pub "init_hs_data"]
private def msg154 : GTerm := .app "hkdf" [.pub "cert", msg153, .pub "1", .pub "finished"]
private def msg155 : GTerm := .app "pair" [.pub "Key_Exchange_Resp", msg148]
private def msg156 : GTerm := .app "union" [msg155, msg86]
private def msg157 : GTerm := .app "union" [msg80, msg156]
private def msg158 : GTerm := .app "union" [msg108, msg157]
private def msg159 : GTerm := .app "union" [msg79, msg158]

def bs39 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"digest", .msg⟩, msg56),
  (⟨"f", .msg⟩, .pub "NULL"),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg159),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i39 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [110])⟩
def s39 : ExecTrace := runStep transition s38 i39
private def msg160 : GTerm := .app "pair" [.pub "1", .pub "NULL"]
private def msg161 : GTerm := .app "pair" [.pub "Finish", msg160]
private def msg162 : GTerm := .app "pair" [.pub "Finish", msg161]
private def msg163 : GTerm := .app "union" [msg162, msg159]
private def msg164 : GTerm := .app "pair" [msg56, msg163]
private def msg165 : GTerm := .app "pair" [msg49, msg164]
private def msg166 : GTerm := .app "h" [msg165]
private def msg167 : GTerm := .app "hmac" [msg166, msg154]
private def msg168 : GTerm := .app "pair" [.pub "1", msg167]
private def msg169 : GTerm := .app "pair" [.pub "Finish", msg168]
def i40 : transition.Input := ⟨.isend, (msg169 : GTerm).eval sig⟩
def s40 : ExecTrace := runStep transition s39 i40

def bs41 : TamarinDyLean.Replay.Bindings :=
  [(⟨"kuid", .fresh⟩, .fresh 116),
  (⟨"ltkR", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"K2_Transcript_HMAC", .msg⟩, msg165),
  (⟨"VCATrancript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certR", .msg⟩, msg53),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"in_finished_key", .msg⟩, msg154),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg158),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somedigestI", .msg⟩, .pub "NULL"),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i41 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [105, 59, 115])⟩
def s41 : ExecTrace := runStep transition s40 i41
private def msg170 : GTerm := .app "pair" [.pub "Finish_Rsp", msg160]
private def msg171 : GTerm := .app "union" [msg170, msg158]
private def msg172 : GTerm := .app "pair" [.pub "Finish", msg169]
private def msg173 : GTerm := .app "union" [msg172, msg171]
private def msg174 : GTerm := .app "pair" [msg56, msg173]
private def msg175 : GTerm := .app "pair" [msg49, msg174]
private def msg176 : GTerm := .app "h" [msg175]
private def msg177 : GTerm := .app "hmac" [msg176, msg140]
private def msg178 : GTerm := .app "pair" [.pub "1", msg177]
private def msg179 : GTerm := .app "pair" [.pub "Finish_Rsp", msg178]
def i42 : transition.Input := ⟨.isend, (msg179 : GTerm).eval sig⟩
def s42 : ExecTrace := runStep transition s41 i42
private def msg180 : GTerm := .app "union" [msg172, msg158]

def bs43 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"kuid", .fresh⟩, .fresh 122),
  (⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"K1_Transcript_HMAC", .msg⟩, msg175),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certI", .msg⟩, msg53),
  (⟨"digest", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"in_finished_key", .msg⟩, msg140),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg180),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i43 : transition.Input := ⟨.rule ⟨42, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [112, 59, 121])⟩
def s43 : ExecTrace := runStep transition s42 i43
private def msg181 : GTerm := .app "union" [msg78, msg159]

def bs44 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certI", .msg⟩, msg53),
  (⟨"digestR", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg181),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i44 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [110, 59])⟩
def s44 : ExecTrace := runStep transition s38 i44
private def msg182 : GTerm := .app "pair" [.pub "Deliver_Encap_Digest", msg57]
def i45 : transition.Input := ⟨.isend, (msg182 : GTerm).eval sig⟩
def s45 : ExecTrace := runStep transition s44 i45

def bs46 : TamarinDyLean.Replay.Bindings :=
  [(⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"VCATrancript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"digest_init", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg181),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somedigestI", .msg⟩, .pub "NULL"),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i46 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [105, 115])⟩
def s46 : ExecTrace := runStep transition s45 i46
private def msg183 : GTerm := .app "pair" [.pub "Encap_Ack_GetCertificate", .pub "1"]
def i47 : transition.Input := ⟨.isend, (msg183 : GTerm).eval sig⟩
def s47 : ExecTrace := runStep transition s46 i47

def bs48 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certI", .msg⟩, msg53),
  (⟨"digestR", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg181),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i48 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs48, [112, 120, 59])⟩
def s48 : ExecTrace := runStep transition s47 i48
private def msg184 : GTerm := .app "pair" [.pub "Deliver_Encap_Digest", msg70]
def i49 : transition.Input := ⟨.isend, (msg184 : GTerm).eval sig⟩
def s49 : ExecTrace := runStep transition s48 i49

def bs50 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"rootKey", .fresh⟩, .fresh 50),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"AR", .msg⟩, msg0),
  (⟨"CR", .msg⟩, .pub "1"),
  (⟨"VCATrancript", .msg⟩, msg49),
  (⟨"VR", .msg⟩, msg0),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"digest_init", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg181),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"someVCATranscriptR", .msg⟩, msg49),
  (⟨"somealg", .msg⟩, .pub "1"),
  (⟨"somedigestI", .msg⟩, .pub "NULL"),
  (⟨"someoptionsTranscriptR", .msg⟩, msg77),
  (⟨"somepkI", .msg⟩, .pub "NULL"),
  (⟨"somepubKI", .msg⟩, .pub "NULL"),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i50 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs50, [117, 52, 91, 125])⟩
def s50 : ExecTrace := runStep transition s49 i50
private def msg185 : GTerm := .app "pair" [.pub "Encap_Ack", .pub "1"]
def i51 : transition.Input := ⟨.isend, (msg185 : GTerm).eval sig⟩
def s51 : ExecTrace := runStep transition s50 i51

def bs52 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certI", .msg⟩, msg53),
  (⟨"digest", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg158),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i52 : transition.Input := ⟨.rule ⟨43, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs52, [122, 59, 131])⟩
def s52 : ExecTrace := runStep transition s51 i52
private def msg186 : GTerm := .app "pair" [msg163, msg56]
private def msg187 : GTerm := .app "pair" [msg56, msg186]
private def msg188 : GTerm := .app "pair" [msg49, msg187]
private def msg189 : GTerm := .app "h" [msg188]
private def msg190 : GTerm := .app "sign" [msg189, .fresh 55]
private def msg191 : GTerm := .app "pair" [msg56, msg190]
private def msg192 : GTerm := .app "pair" [msg163, msg191]
private def msg193 : GTerm := .app "pair" [msg56, msg192]
private def msg194 : GTerm := .app "pair" [msg49, msg193]
private def msg195 : GTerm := .app "h" [msg194]
private def msg196 : GTerm := .app "hmac" [msg195, msg154]
private def msg197 : GTerm := .app "pair" [msg190, msg196]
private def msg198 : GTerm := .app "pair" [.pub "1", msg197]
private def msg199 : GTerm := .app "pair" [.pub "Finish", msg198]
def i53 : transition.Input := ⟨.isend, (msg199 : GTerm).eval sig⟩
def s53 : ExecTrace := runStep transition s52 i53

def bs54 : TamarinDyLean.Replay.Bindings :=
  [(⟨"kuid", .fresh⟩, .fresh 137),
  (⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"ltkR", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"sid", .fresh⟩, .fresh 89),
  (⟨"tidR", .fresh⟩, .fresh 18),
  (⟨"K2_Transcript_HMAC", .msg⟩, msg194),
  (⟨"K2_Transcript_sign", .msg⟩, msg188),
  (⟨"VCATrancript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certR", .msg⟩, msg53),
  (⟨"digest_init", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"in_finished_key", .msg⟩, msg154),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg158),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkI", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i54 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs54, [127, 59, 136])⟩
def s54 : ExecTrace := runStep transition s53 i54
private def msg200 : GTerm := .app "pair" [.pub "Finish_Rsp", msg170]
private def msg201 : GTerm := .app "union" [msg200, msg158]
private def msg202 : GTerm := .app "pair" [.pub "Finish", msg199]
private def msg203 : GTerm := .app "union" [msg202, msg201]
private def msg204 : GTerm := .app "pair" [msg203, msg56]
private def msg205 : GTerm := .app "pair" [msg56, msg204]
private def msg206 : GTerm := .app "pair" [msg49, msg205]
private def msg207 : GTerm := .app "h" [msg206]
private def msg208 : GTerm := .app "hmac" [msg207, msg140]
private def msg209 : GTerm := .app "pair" [.pub "1", msg208]
private def msg210 : GTerm := .app "pair" [.pub "Finish_Rsp", msg209]
def i55 : transition.Input := ⟨.isend, (msg210 : GTerm).eval sig⟩
def s55 : ExecTrace := runStep transition s54 i55
private def msg211 : GTerm := .app "union" [msg202, msg158]

def bs56 : TamarinDyLean.Replay.Bindings :=
  [(⟨"initSessionId", .fresh⟩, .fresh 95),
  (⟨"kuid", .fresh⟩, .fresh 143),
  (⟨"ltkI", .fresh⟩, .fresh 55),
  (⟨"oidI", .fresh⟩, .fresh 6),
  (⟨"oidR", .fresh⟩, .fresh 6),
  (⟨"privKey", .fresh⟩, .fresh 94),
  (⟨"sid", .fresh⟩, .fresh 85),
  (⟨"tid", .fresh⟩, .fresh 12),
  (⟨"K1_Transcript_HMAC", .msg⟩, msg206),
  (⟨"VCATranscript", .msg⟩, msg49),
  (⟨"bindSid", .msg⟩, msg152),
  (⟨"certI", .msg⟩, msg53),
  (⟨"digestR", .msg⟩, msg56),
  (⟨"handshake_secret", .msg⟩, msg105),
  (⟨"in_finished_key", .msg⟩, msg140),
  (⟨"init_finished_key", .msg⟩, msg154),
  (⟨"init_handshake_secret", .msg⟩, msg153),
  (⟨"messageTranscript", .msg⟩, msg211),
  (⟨"resp_finished_key", .msg⟩, msg140),
  (⟨"somepkR", .msg⟩, msg51),
  (⟨"use_psk", .msg⟩, .pub "FALSE"),
  (⟨"version", .msg⟩, .pub "1")]
def i56 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs56, [133, 59, 142])⟩
def s56 : ExecTrace := runStep transition s55 i56

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "1", .pub "1"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.createDevice.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Version_FirstRequest.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 15) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Version_FirstResponse.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 21) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.pub "1") _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Capabilities_Request.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 28) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Capabilities_Response.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 33) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Algorithms_Request.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 38) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.pub "1") _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Algorithms_Response.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 45) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Algorithms_ProcessResponse.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.CreateRootCert.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.A_getCertHonest.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Digest_Request.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.sent 63) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Digest_Response.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 68) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Digest_ReceiveUnknownDigest.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Certificate_Request.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.sent 75) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Certificate_Response.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.sent 80) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Certificate_ProcessAndVerify.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Spawn_new_Session.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Spawn_new_Session.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_KE_Request.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.sent 98) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_KE_Response.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (Deriv.sound sig s36 (.sent 106) _ (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_KE_ProcessAndVerify.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Finish_Request.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (Deriv.sound sig s39 (.sent 113) _ (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_Finish_Response.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (Deriv.sound sig s41 (.sent 119) _ (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_Finish_ProcessAndVerify.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r38 i44 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_DeliverEncap_SendDigest.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (Deriv.sound sig s44 (.sent 113) _ (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_EncapsResponseAck_RecvDigestGetCertificate.deep bs46 (by native_decide) (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (Deriv.sound sig s46 (.sent 118) _ (by native_decide))
theorem r48 : s48.Reachable transition := reachable_step r47 i48 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_DeliverEncap_SendCertificate.deep bs48 (by native_decide) (by native_decide))
theorem r49 : s49.Reachable transition := reachable_step r48 i49 (Deriv.sound sig s48 (.app "pair" [.pub "Deliver_Encap_Digest", .app "snd" [.sent 123]]) _ (by native_decide))
theorem r50 : s50.Reachable transition := reachable_step r49 i50 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_EncapsResponseAck_RecvCertificate.deep bs50 (by native_decide) (by native_decide))
theorem r51 : s51.Reachable transition := reachable_step r50 i51 (Deriv.sound sig s50 (.sent 129) _ (by native_decide))
theorem r52 : s52.Reachable transition := reachable_step r51 i52 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_FinishMutualAuth_Request.deep bs52 (by native_decide) (by native_decide))
theorem r53 : s53.Reachable transition := reachable_step r52 i53 (Deriv.sound sig s52 (.sent 134) _ (by native_decide))
theorem r54 : s54.Reachable transition := reachable_step r53 i54 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.R_FinishMutualAuth_Response.deep bs54 (by native_decide) (by native_decide))
theorem r55 : s55.Reachable transition := reachable_step r54 i55 (Deriv.sound sig s54 (.sent 140) _ (by native_decide))
theorem r56 : s56.Reachable transition := reachable_step r55 i56 (TamarinDyLean.Replay.wf sig composition_spdm_fix_sanity.I_FinishMutualAuth_ProcessAndVerify.deep bs56 (by native_decide) (by native_decide))
#tamarin_model_correspondence

namespace At43
theorem reachable : s43.Reachable transition := r43
theorem linear : Linear TamarinDyLean.DFact s43 := linear_of_nodup s43 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s43 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem can_reach_VCA_init.proof : composition_spdm_fix_sanity.can_reach_VCA_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_VCA_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_VCA_resp.proof : composition_spdm_fix_sanity.can_reach_VCA_resp :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_VCA_resp.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_ke_req_init.proof : composition_spdm_fix_sanity.can_reach_ke_req_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_ke_req_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_ke_resp.proof : composition_spdm_fix_sanity.can_reach_ke_resp :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_ke_resp.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_fin_resp.proof : composition_spdm_fix_sanity.can_reach_fin_resp :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_fin_resp.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_fin_req_init.proof : composition_spdm_fix_sanity.can_reach_fin_req_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_fin_req_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_ke_rec_init.proof : composition_spdm_fix_sanity.can_reach_ke_rec_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_ke_rec_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩

theorem can_reach_fin_rec_init.proof : composition_spdm_fix_sanity.can_reach_fin_rec_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_fin_rec_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s43, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s43) (by native_decide)⟩
end At43

namespace At50
theorem reachable : s50.Reachable transition := r50
theorem linear : Linear TamarinDyLean.DFact s50 := linear_of_nodup s50 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s50 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem can_reach_encap_digest_init.proof : composition_spdm_fix_sanity.can_reach_encap_digest_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_encap_digest_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s50, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s50) (by native_decide)⟩

theorem can_reach_encap_digest_resp.proof : composition_spdm_fix_sanity.can_reach_encap_digest_resp :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_encap_digest_resp.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s50, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s50) (by native_decide)⟩

theorem can_reach_encap_cert_init.proof : composition_spdm_fix_sanity.can_reach_encap_cert_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_encap_cert_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s50, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s50) (by native_decide)⟩

theorem can_reach_encap_cert_resp.proof : composition_spdm_fix_sanity.can_reach_encap_cert_resp :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_encap_cert_resp.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s50, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s50) (by native_decide)⟩
end At50

namespace At56
theorem reachable : s56.Reachable transition := r56
theorem linear : Linear TamarinDyLean.DFact s56 := linear_of_nodup s56 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s56 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem can_reach_encap_ack_init.proof : composition_spdm_fix_sanity.can_reach_encap_ack_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_encap_ack_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s56, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s56) (by native_decide)⟩

theorem can_reach_end_mutualAuth_resp.proof : composition_spdm_fix_sanity.can_reach_end_mutualAuth_resp :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_end_mutualAuth_resp.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s56, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s56) (by native_decide)⟩

theorem can_reach_end_mutualAuth_init.proof : composition_spdm_fix_sanity.can_reach_end_mutualAuth_init :=
  (semantics_iff composition_spdm_fix_sanity.can_reach_end_mutualAuth_init.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s56, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s56) (by native_decide)⟩
end At56
end composition_spdm_fix_sanity.Replay
