-- The replay of Tamarin's trace for lemma `functional_env1` of `examples/csf18-alethea/alethea_selectionphase_malS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf18_alethea.alethea_selectionphase_malS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf18_alethea.alethea_selectionphase_malS.ReplayModel

set_option tamarin.corpusLemmas true

namespace alethea_selectionphase_malS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "D1")]
def i1 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 5), (⟨"X", .pub⟩, .pub "D2")]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skD1", .fresh⟩, .fresh 0), (⟨"skD2", .fresh⟩, .fresh 5), (⟨"x1", .fresh⟩, .fresh 10), (⟨"x2", .fresh⟩, .fresh 11)]
def i3 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "ySG", .app "h" [.app "pair" [.pub "H1", .fresh 10]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "ys", .app "union" [.app "pair" [.app "h" [.app "pair" [.pub "H1", .fresh 10]], .pub "1"], .app "pair" [.app "h" [.app "pair" [.pub "H2", .fresh 11]], .pub "2"]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "aenc" [.fresh 10, .app "pk" [.fresh 0]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"skD", .fresh⟩, .fresh 0), (⟨"x", .msg⟩, .fresh 10), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i7 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13, 26])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [28])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [30])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "aenc" [.fresh 11, .app "pk" [.fresh 5]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"skD", .fresh⟩, .fresh 5), (⟨"x", .msg⟩, .fresh 11), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i11 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [14, 34])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"no1", .msg⟩, .pub "1"), (⟨"no2", .msg⟩, .pub "2"), (⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [19, 24])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"E", .pub⟩, .pub "E")]
def i13 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [18, 40])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"no1", .msg⟩, .pub "1"), (⟨"no2", .msg⟩, .pub "2"), (⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"ySG", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [38, 22])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ySG", .app "h" [.app "pair" [.pub "H1", .fresh 10]]]), (⟨"A", .pub⟩, .pub "BB")]
def i15 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [44])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ySG", .app "h" [.app "pair" [.pub "H1", .fresh 10]]]), (⟨"A", .pub⟩, .pub "BB")]
def i16 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [46])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ySG", .app "h" [.app "pair" [.pub "H1", .fresh 10]]]), (⟨"A", .pub⟩, .pub "BB")]
def i17 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [46])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "1"), (⟨"A", .pub⟩, .pub "E")]
def i18 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [42])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "1"), (⟨"A", .pub⟩, .pub "E")]
def i19 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [53])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ySG", .app "h" [.app "pair" [.pub "H1", .fresh 10]]]), (⟨"A", .pub⟩, .pub "BB")]
def i20 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [46])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ys", .app "union" [.app "pair" [.app "h" [.app "pair" [.pub "H1", .fresh 10]], .pub "1"], .app "pair" [.app "h" [.app "pair" [.pub "H2", .fresh 11]], .pub "2"]]]), (⟨"A", .pub⟩, .pub "BB")]
def i21 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [39])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ys", .app "union" [.app "pair" [.app "h" [.app "pair" [.pub "H1", .fresh 10]], .pub "1"], .app "pair" [.app "h" [.app "pair" [.pub "H2", .fresh 11]], .pub "2"]]]), (⟨"A", .pub⟩, .pub "BB")]
def i22 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [60])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"no1", .msg⟩, .pub "1"), (⟨"no2", .msg⟩, .pub "2"), (⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i23 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [17, 63])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"no1", .msg⟩, .pub "1"), (⟨"no2", .msg⟩, .pub "2"), (⟨"noSel", .msg⟩, .pub "1"), (⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"ySG", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i24 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [65, 56, 58])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ys", .app "union" [.app "pair" [.app "h" [.app "pair" [.pub "H1", .fresh 10]], .pub "1"], .app "pair" [.app "h" [.app "pair" [.pub "H2", .fresh 11]], .pub "2"]]]), (⟨"A", .pub⟩, .pub "BB")]
def i25 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [60])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"no1", .msg⟩, .pub "1"), (⟨"no2", .msg⟩, .pub "2"), (⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"yD", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i26 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [15, 32, 68])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"yD", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"ySG", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i27 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [70, 49])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i28 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [36])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i29 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [73])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "ys", .app "union" [.app "pair" [.app "h" [.app "pair" [.pub "H1", .fresh 10]], .pub "1"], .app "pair" [.app "h" [.app "pair" [.pub "H2", .fresh 11]], .pub "2"]]]), (⟨"A", .pub⟩, .pub "BB")]
def i30 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [60])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"no1", .msg⟩, .pub "1"), (⟨"no2", .msg⟩, .pub "2"), (⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"yD", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i31 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [16, 75, 77])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"y1", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"y2", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"yD", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 11]]), (⟨"ySG", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 10]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i32 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [79, 51])⟩
def s32 : ExecTrace := runStep transition s31 i32

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.publickeyinfrastructure.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "S", .app "pair" [.pub "ySG", .app "h" [.app "pair" [.pub "H1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H1", .app "pair" [.pub "D1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 10, .pub "1"]]]])]]]]]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "S", .app "pair" [.pub "ys", .app "union" [.app "pair" [.app "h" [.app "pair" [.pub "H1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H1", .app "pair" [.pub "D1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 10, .pub "1"]]]])]]]]]], .pub "1"], .app "pair" [.app "h" [.app "pair" [.pub "H2", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H2", .app "pair" [.pub "D2", .app "pair" [.app "pk" [.fresh 5], .app "pair" [.fresh 11, .pub "2"]]]])]]]]]], .pub "2"]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "S", .app "aenc" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H1", .app "pair" [.pub "D1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 10, .pub "1"]]]])]]]], .app "fst" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H1", .app "pair" [.pub "D1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 10, .pub "1"]]]])]]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.D_4.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanOut_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "S", .app "aenc" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H2", .app "pair" [.pub "D2", .app "pair" [.app "pk" [.fresh 5], .app "pair" [.fresh 11, .pub "2"]]]])]]]], .app "fst" [.app "snd" [.app "snd" [.elem (.app "snd" [.app "snd" [.app "snd" [.sent 20]]]) (.app "pair" [.pub "H2", .app "pair" [.pub "D2", .app "pair" [.app "pk" [.fresh 5], .app "pair" [.fresh 11, .pub "2"]]]])]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.D_4.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.BB_2.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.environment_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.BB_8.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanOut_A.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanOut_A.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanOut_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.A_3.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.A_9.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.H_5.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.H_9.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanOut_S.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_S.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.ChanIn_A.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.H_5.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig alethea_selectionphase_malS.H_9.deep bs32 (by native_decide) (by native_decide))

theorem reachable : s32.Reachable transition := r32

theorem linear : Linear TamarinDyLean.DFact s32 := linear_of_nodup s32 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s32).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s32 alethea_selectionphase_malS.functional_env1.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s32))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s32 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : alethea_selectionphase_malS.functional_env1 := (semantics_iff alethea_selectionphase_malS.functional_env1.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s32, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s32) (by native_decide)⟩
end alethea_selectionphase_malS.Replay
