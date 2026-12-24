-- The replay of Tamarin's trace for lemma `functional3` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_sel_ShHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_ShHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_ShHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace alethea_sel_ShHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "S")]
def i1 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 5), (⟨"X", .pub⟩, .pub "D1")]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 10), (⟨"X", .pub⟩, .pub "D2")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"eskD1", .fresh⟩, .fresh 5), (⟨"eskD2", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2, 7, 12])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 0), (⟨"x1", .fresh⟩, .fresh 24), (⟨"x2", .fresh⟩, .fresh 25), (⟨"epkD1", .msg⟩, .app "pk" [.fresh 5]), (⟨"epkD2", .msg⟩, .app "pk" [.fresh 10]), (⟨"D1", .pub⟩, .pub "D1"), (⟨"D2", .pub⟩, .pub "D2"), (⟨"E", .pub⟩, .pub "E"), (⟨"H1", .pub⟩, .pub "H1"), (⟨"H2", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [18])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.fresh 25, .app "pk" [.fresh 10]]), (⟨"A", .pub⟩, .pub "S")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [29])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.fresh 25, .app "pk" [.fresh 10]]), (⟨"A", .pub⟩, .pub "S")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [32])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"eskD", .fresh⟩, .fresh 10), (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]), (⟨"x", .msg⟩, .fresh 25), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i8 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17, 35])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [37])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [39])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 0), (⟨"x1", .fresh⟩, .fresh 24), (⟨"x2", .fresh⟩, .fresh 25), (⟨"epkD1", .msg⟩, .app "pk" [.fresh 5]), (⟨"epkD2", .msg⟩, .app "pk" [.fresh 10]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"D1", .pub⟩, .pub "D1"), (⟨"D2", .pub⟩, .pub "D2"), (⟨"E", .pub⟩, .pub "E"), (⟨"H1", .pub⟩, .pub "H1"), (⟨"H2", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [27, 30])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]]), (⟨"A", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [43])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]]), (⟨"A", .pub⟩, .pub "S")]
def i13 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [46])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [20, 49])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i15 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [52])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i16 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [54])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i17 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [23, 41, 57])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i18 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [54])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i19 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [19, 61])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"E", .pub⟩, .pub "E")]
def i20 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [21, 64])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i21 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [66])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i22 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [68])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i23 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [68])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 0), (⟨"x1", .fresh⟩, .fresh 24), (⟨"x2", .fresh⟩, .fresh 25), (⟨"epkD1", .msg⟩, .app "pk" [.fresh 5]), (⟨"epkD2", .msg⟩, .app "pk" [.fresh 10]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"D1", .pub⟩, .pub "D1"), (⟨"D2", .pub⟩, .pub "D2"), (⟨"E", .pub⟩, .pub "E"), (⟨"H1", .pub⟩, .pub "H1"), (⟨"H2", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i24 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [44, 73])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]), (⟨"A", .pub⟩, .pub "S")]
def i25 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [75])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]), (⟨"A", .pub⟩, .pub "S")]
def i26 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [77])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i27 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [51, 80])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i28 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [82])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i29 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [84])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i30 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [84])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i31 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [59, 89])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i32 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [84])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"r", .msg⟩, .pub "2"), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i33 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [63, 92, 71])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.fresh 24, .app "pk" [.fresh 5]]), (⟨"A", .pub⟩, .pub "S")]
def i34 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [28])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.fresh 24, .app "pk" [.fresh 5]]), (⟨"A", .pub⟩, .pub "S")]
def i35 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [95])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"eskD", .fresh⟩, .fresh 5), (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]), (⟨"x", .msg⟩, .fresh 24), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i36 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [16, 98])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i37 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [100])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i38 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [102])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i39 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [54])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i40 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [22, 104, 106])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 24]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 25]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i41 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [108, 87])⟩
def s41 : ExecTrace := runStep transition s40 i41

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.publickeyinfrastructure.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.S_1a.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.D_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.S_1b.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.BB_1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.H_5.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.A_1.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.environment_2.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.S_2b.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.BB_2.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.H_9.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.A_2.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_A.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.D_1.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanOut_S.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_S.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.ChanIn_A.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.H_5.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig alethea_sel_ShHh.H_9.deep bs41 (by native_decide) (by native_decide))

theorem reachable : s41.Reachable transition := r41

theorem linear : Linear TamarinDyLean.DFact s41 := linear_of_nodup s41 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s41).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s41 alethea_sel_ShHh.functional3.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s41))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s41 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : alethea_sel_ShHh.functional3 := (semantics_iff alethea_sel_ShHh.functional3.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s41, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s41) (by native_decide)⟩
end alethea_sel_ShHh.Replay
