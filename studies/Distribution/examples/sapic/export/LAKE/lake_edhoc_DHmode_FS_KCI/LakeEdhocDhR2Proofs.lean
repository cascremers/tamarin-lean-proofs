import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean edhoc.deep as edhoc.Replay
namespace edhoc.Replay
open DY Tamarin

-- Shared subterms of the handshake messages.
def m0 : GTerm := .app "exp" [.pub "g", .fresh 57]
def m1 : GTerm := .app "pair" [.pub "C_I", .pub "AD"]
def m2 : GTerm := .app "pair" [m0, m1]
def m3 : GTerm := .app "pair" [.pub "m2", m2]
def m4 : GTerm := .app "exp" [.pub "g", .fresh 71]
def m5 : GTerm := .app "pk" [.fresh 6]
def m6 : GTerm := .app "pair" [m4, .pub "C_R"]
def m7 : GTerm := .app "pair" [.pub "C_I", m6]
def m8 : GTerm := .app "pair" [.pub "AD", m7]
def m9 : GTerm := .app "pair" [.pub "C_I", m8]
def m10 : GTerm := .app "pair" [m0, m9]
def m11 : GTerm := .app "pair" [.pub "m2", m10]
def m12 : GTerm := .app "hash" [m11]
def m13 : GTerm := .app "pair" [m5, .pub "AD_2"]
def m14 : GTerm := .app "pair" [m12, m13]
def m15 : GTerm := .app "exp" [m0, .fresh 71]
def m16 : GTerm := .app "hkdfextract" [.pub "null", m15]
def m17 : GTerm := .app "pair" [m12, .pub "TagK_2m"]
def m18 : GTerm := .app "hkdfexpand" [m16, m17]
def m19 : GTerm := .app "senc" [m14, m18]
def m20 : GTerm := .app "pair" [.pub "AD_2", m19]
def m21 : GTerm := .app "pair" [m12, m20]
def m22 : GTerm := .app "pair" [m5, m21]
def m23 : GTerm := .app "sign" [m22, .fresh 6]
def m24 : GTerm := .app "pair" [m23, .pub "AD_2"]
def m25 : GTerm := .app "pair" [m5, m24]
def m26 : GTerm := .app "pair" [m12, .pub "TagK_2e"]
def m27 : GTerm := .app "hkdfexpand" [m16, m26]
def m28 : GTerm := .app "senc" [m25, m27]
def m29 : GTerm := .app "pair" [.pub "C_R", m28]
def m30 : GTerm := .app "pair" [m4, m29]
def m31 : GTerm := .app "pair" [.pub "C_I", m30]
def m32 : GTerm := .app "pk" [.fresh 9]
def m33 : GTerm := .app "pair" [m28, .pub "C_R"]
def m34 : GTerm := .app "pair" [m12, m33]
def m35 : GTerm := .app "hash" [m34]
def m36 : GTerm := .app "pair" [m32, .pub "AD_3"]
def m37 : GTerm := .app "pair" [m35, m36]
def m38 : GTerm := .app "exp" [m4, .fresh 57]
def m39 : GTerm := .app "hkdfextract" [.pub "null", m38]
def m40 : GTerm := .app "pair" [m35, .pub "TagK_3m"]
def m41 : GTerm := .app "hkdfexpand" [m39, m40]
def m42 : GTerm := .app "senc" [m37, m41]
def m43 : GTerm := .app "pair" [.pub "AD_3", m42]
def m44 : GTerm := .app "pair" [m35, m43]
def m45 : GTerm := .app "pair" [m32, m44]
def m46 : GTerm := .app "sign" [m45, .fresh 9]
def m47 : GTerm := .app "pair" [m46, .pub "AD_3"]
def m48 : GTerm := .app "pair" [m32, m47]
def m49 : GTerm := .app "pair" [m35, .pub "TagK_3ae"]
def m50 : GTerm := .app "hkdfexpand" [m39, m49]
def m51 : GTerm := .app "senc" [m48, m50]
def m52 : GTerm := .app "pair" [m51, .pub "AD_3"]
def m53 : GTerm := .app "pair" [.pub "C_R", m52]

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skR.1", .fresh⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [22])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [26])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i13 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [28])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i14 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [30])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i15 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [32])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i16 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [34])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i17 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [36])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i18 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [38])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i19 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [41])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i20 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [44])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i21 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [47])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i22 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i23 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [53])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57)]
def i24 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [56])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57)]
def i25 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [59])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57)]
def i26 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [61])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6)]
def i27 : transition.Input := ⟨.rule ⟨54, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [51])⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (m3 : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i29 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [66, 68])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i30 : transition.Input := ⟨.rule ⟨56, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [70])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i31 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [73])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i32 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [75])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i33 : transition.Input := ⟨.rule ⟨74, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [77])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i34 : transition.Input := ⟨.rule ⟨75, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [79])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (m31 : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"rC_R.1", .msg⟩, .pub "C_R")]
def i36 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [63, 84])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"rC_R.1", .msg⟩, .pub "C_R")]
def i37 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [86])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"rC_R.1", .msg⟩, .pub "C_R"),
  (⟨"x.5", .msg⟩, m25),
  (⟨"x.6", .msg⟩, m27)]
def i38 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [88])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"plaintext_2.1", .msg⟩, m25),
  (⟨"rC_R.1", .msg⟩, .pub "C_R")]
def i39 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [90])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"plaintext_2.1", .msg⟩, m25),
  (⟨"rC_R.1", .msg⟩, .pub "C_R")]
def i40 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [92])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"pkR.1", .msg⟩, m5),
  (⟨"plaintext_2.1", .msg⟩, m25),
  (⟨"rAD_2.1", .msg⟩, .pub "AD_2"),
  (⟨"rC_R.1", .msg⟩, .pub "C_R"),
  (⟨"signed.1", .msg⟩, m23)]
def i41 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [94])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"pkR.1", .msg⟩, m5),
  (⟨"plaintext_2.1", .msg⟩, m25),
  (⟨"rAD_2.1", .msg⟩, .pub "AD_2"),
  (⟨"rC_R.1", .msg⟩, .pub "C_R"),
  (⟨"signed.1", .msg⟩, m23)]
def i42 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [96])⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"pkR.1", .msg⟩, m5),
  (⟨"plaintext_2.1", .msg⟩, m25),
  (⟨"rAD_2.1", .msg⟩, .pub "AD_2"),
  (⟨"rC_R.1", .msg⟩, .pub "C_R"),
  (⟨"signed.1", .msg⟩, m23)]
def i43 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [98])⟩
def s43 : ExecTrace := runStep transition s42 i43
def bs44 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"x2.1", .fresh⟩, .fresh 57),
  (⟨"cypher_2.1", .msg⟩, m28),
  (⟨"gY.1", .msg⟩, m4),
  (⟨"pkR.1", .msg⟩, m5),
  (⟨"plaintext_2.1", .msg⟩, m25),
  (⟨"rAD_2.1", .msg⟩, .pub "AD_2"),
  (⟨"rC_R.1", .msg⟩, .pub "C_R"),
  (⟨"signed.1", .msg⟩, m23)]
def i44 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [100])⟩
def s44 : ExecTrace := runStep transition s43 i44
def i45 : transition.Input := ⟨.isend, (m53 : GTerm).eval sig⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i46 : transition.Input := ⟨.rule ⟨76, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [81, 105])⟩
def s46 : ExecTrace := runStep transition s45 i46
def bs47 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i47 : transition.Input := ⟨.rule ⟨77, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs47, [107])⟩
def s47 : ExecTrace := runStep transition s46 i47
def bs48 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I"),
  (⟨"x.5", .msg⟩, m48),
  (⟨"x.6", .msg⟩, m50)]
def i48 : transition.Input := ⟨.rule ⟨78, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs48, [109])⟩
def s48 : ExecTrace := runStep transition s47 i48
def bs49 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"plaintext_3.2", .msg⟩, m48),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i49 : transition.Input := ⟨.rule ⟨79, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs49, [111])⟩
def s49 : ExecTrace := runStep transition s48 i49
def bs50 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"plaintext_3.2", .msg⟩, m48),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i50 : transition.Input := ⟨.rule ⟨80, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs50, [113])⟩
def s50 : ExecTrace := runStep transition s49 i50
def bs51 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"Signed3.2", .msg⟩, m46),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"pkI.1", .msg⟩, m32),
  (⟨"plaintext_3.2", .msg⟩, m48),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i51 : transition.Input := ⟨.rule ⟨81, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs51, [115])⟩
def s51 : ExecTrace := runStep transition s50 i51
def bs52 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"Signed3.2", .msg⟩, m46),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"pkI.1", .msg⟩, m32),
  (⟨"plaintext_3.2", .msg⟩, m48),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i52 : transition.Input := ⟨.rule ⟨82, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs52, [117])⟩
def s52 : ExecTrace := runStep transition s51 i52
def bs53 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"Signed3.2", .msg⟩, m46),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"pkI.1", .msg⟩, m32),
  (⟨"plaintext_3.2", .msg⟩, m48),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i53 : transition.Input := ⟨.rule ⟨84, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs53, [119])⟩
def s53 : ExecTrace := runStep transition s52 i53
def bs54 : TamarinDyLean.Replay.Bindings := [(⟨"kI.1", .fresh⟩, .fresh 12),
  (⟨"kR.1", .fresh⟩, .fresh 15),
  (⟨"skI.1", .fresh⟩, .fresh 9),
  (⟨"skR.1", .fresh⟩, .fresh 6),
  (⟨"y.1", .fresh⟩, .fresh 71),
  (⟨"Signed3.2", .msg⟩, m46),
  (⟨"cypher_3.2", .msg⟩, m51),
  (⟨"gX.3", .msg⟩, m0),
  (⟨"mcorr.1", .msg⟩, .pub "m2"),
  (⟨"pkI.1", .msg⟩, m32),
  (⟨"plaintext_3.2", .msg⟩, m48),
  (⟨"rAD.1", .msg⟩, .pub "AD"),
  (⟨"rAD_3.2", .msg⟩, .pub "AD_3"),
  (⟨"rC_I.1", .msg⟩, .pub "C_I")]
def i54 : transition.Input := ⟨.rule ⟨85, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs54, [121])⟩
def s54 : ExecTrace := runStep transition s53 i54

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig p_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig p_1_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig newskRskey_0_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig newskIskey_0_11.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig newkI_0_111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig newkR_0_1111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig outpkskRskeypkskIskeygkIgkR_0_11111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig eventSharekI_0_111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig eventSharekR_0_1111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig eventHonnestpkskRskeyResp_0_11111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig eventHonnestpkskIskeyInit_0_111111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig eventHonnestDHgkRResp_0_1111111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig eventHonnestDHgkIInit_0_11111111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig p_0_111111111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig p_1_111111111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig p_0_1111111111111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig p_0_11111111111111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig p_0_111111111111111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig p_0_1111111111111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig p_0_11111111111111111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig p_0_111111111111111111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig IskIskey_0_1111111111111111111.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig newx_0_11111111111111111111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig eventSharex_0_111111111111111111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig outmgxCIAD_0_1111111111111111111111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig RskRskeykR_0_111111111111111112.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.sent 64) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig inmcorrgXrCIrAD_0_1111111111111111121.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig newy_0_11111111111111111211.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig eventSharey_0_111111111111111112111.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig ifmcorrm_1_1111111111111111121111.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig eventDerivedRpkskRskeyhkdfextractnullgXy_0_11111111111111111211112.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig outrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKe_0_111111111111111112111121.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.sent 82) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig inCIgYrCRcypher_0_11111111111111111111111.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_0_111111111111111111111111.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_1_111111111111111111111111.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_2_111111111111111111111111.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig letpkRsignedrADplaintext_0_1111111111111111111111111.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig letpkRsignedrADplaintext_1_1111111111111111111111111.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig ifverifysignedpkRhashmgxCIADCIgYrCRrADsenchashmgxCIADCIgYrCRpkRrADhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKmpkRtrue_0_11111111111111111111111111.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig eventAcceptIpkskIskeypkRhkdfextractnullgYxhkdfextractnullgYx_0_111111111111111111111111111.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig outrCRsencpkskIskeysignpkskIskeyhashhashmgxCIADCIgYrCRcypherrCRADsenchashhashmgxCIADCIgYrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgYxhashhashmgxCIADCIgYrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgYxhashhashmgxCIADCIgYrCRcypherrCRTagKaeAD_0_1111111111111111111111111111.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (Deriv.sound sig s44 (.sent 103) _ (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig inCRcypherrAD_0_1111111111111111121111211.deep bs46 (by native_decide) (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (TamarinDyLean.Replay.wf sig letplaintextsdeccypherhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_0_11111111111111111211112111.deep bs47 (by native_decide) (by native_decide))
theorem r48 : s48.Reachable transition := reachable_step r47 i48 (TamarinDyLean.Replay.wf sig letplaintextsdeccypherhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_1_11111111111111111211112111.deep bs48 (by native_decide) (by native_decide))
theorem r49 : s49.Reachable transition := reachable_step r48 i49 (TamarinDyLean.Replay.wf sig letplaintextsdeccypherhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_2_11111111111111111211112111.deep bs49 (by native_decide) (by native_decide))
theorem r50 : s50.Reachable transition := reachable_step r49 i50 (TamarinDyLean.Replay.wf sig letpkISignedrADplaintext_0_111111111111111112111121111.deep bs50 (by native_decide) (by native_decide))
theorem r51 : s51.Reachable transition := reachable_step r50 i51 (TamarinDyLean.Replay.wf sig letpkISignedrADplaintext_1_111111111111111112111121111.deep bs51 (by native_decide) (by native_decide))
theorem r52 : s52.Reachable transition := reachable_step r51 i52 (TamarinDyLean.Replay.wf sig ifverifySignedpkIhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRrADsenchashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRpkIrADhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKmpkItrue_0_1111111111111111121111211111.deep bs52 (by native_decide) (by native_decide))
theorem r53 : s53.Reachable transition := reachable_step r52 i53 (TamarinDyLean.Replay.wf sig eventAcceptRpkIpkskRskeyhkdfextractnullgXy_0_11111111111111111211112111111.deep bs53 (by native_decide) (by native_decide))
theorem r54 : s54.Reachable transition := reachable_step r53 i54 (TamarinDyLean.Replay.wf sig eventAcceptRpkIpkskRskeyhkdfextractnullgXy_0_111111111111111112111121111111.deep bs54 (by native_decide) (by native_decide))

theorem reachable : s54.Reachable transition := r54

theorem linear : Linear TamarinDyLean.DFact s54 := linear_of_nodup s54 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s54 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executableR2_proof : executableR2 := by
  apply (semantics_iff executableR2.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s54, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s54) (by native_decide)⟩

end edhoc.Replay
