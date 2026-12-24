-- The replay of Tamarin's trace for lemma `functional3` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_sel_SmHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace aletheaD_sel_SmHh.Replay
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
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lskD1", .fresh⟩, .fresh 5), (⟨"lskD2", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2, 7, 12])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"lskD", .fresh⟩, .fresh 5), (⟨"rPrime", .fresh⟩, .fresh 25), (⟨"sskD", .fresh⟩, .fresh 24), (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [16])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"lskD", .fresh⟩, .fresh 10), (⟨"rPrime", .fresh⟩, .fresh 31), (⟨"sskD", .fresh⟩, .fresh 30), (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 30], .fresh 31, .app "pk" [.fresh 0]], .fresh 10]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [34])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 30], .fresh 31, .app "pk" [.fresh 0]], .fresh 10]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [37])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"eps", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 30], .fresh 31, .app "pk" [.fresh 0]], .fresh 10]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [22, 39])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "pseudonym", .app "pk" [.fresh 30]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i10 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [35])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "pseudonym", .app "pk" [.fresh 30]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [44])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "SG", .app "pk" [.fresh 30]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 24], .fresh 25, .app "pk" [.fresh 0]], .fresh 5]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i13 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [28])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 24], .fresh 25, .app "pk" [.fresh 0]], .fresh 5]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i14 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [50])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"eps", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 24], .fresh 25, .app "pk" [.fresh 0]], .fresh 5]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i15 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [21, 52])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.fresh 24], .app "pk" [.fresh 30]]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [19, 57])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"spkDsel", .msg⟩, .app "pk" [.fresh 30]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i18 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [59, 48])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.fresh 24], .app "pk" [.fresh 30]]]), (⟨"A", .pub⟩, .pub "BB")]
def i19 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [60])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.fresh 24], .app "pk" [.fresh 30]]]), (⟨"A", .pub⟩, .pub "BB")]
def i20 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [64])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"eps", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 30], .fresh 31, .app "pk" [.fresh 0]], .fresh 10]), (⟨"spkDD", .msg⟩, .app "pk" [.fresh 30]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [41, 46, 67])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.fresh 30]]), (⟨"A", .pub⟩, .pub "BB")]
def i22 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [62])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.fresh 30]]), (⟨"A", .pub⟩, .pub "BB")]
def i23 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [71])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.fresh 30]]), (⟨"A", .pub⟩, .pub "BB")]
def i24 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [71])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"eps", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 30], .fresh 31, .app "pk" [.fresh 0]], .fresh 10]), (⟨"spkDD", .msg⟩, .app "pk" [.fresh 30]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"spkDsel", .msg⟩, .app "pk" [.fresh 30]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i25 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [69, 76])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.fresh 30]]), (⟨"A", .pub⟩, .pub "BB")]
def i26 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [71])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.fresh 24], .app "pk" [.fresh 30]]]), (⟨"A", .pub⟩, .pub "BB")]
def i27 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [64])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i28 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [18, 81])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"E", .pub⟩, .pub "E")]
def i29 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [20, 84])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i30 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [86])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i31 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [88])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"r", .msg⟩, .pub "2"), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"spkDsel", .msg⟩, .app "pk" [.fresh 30]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i32 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [83, 79, 91])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "pseudonym", .app "pk" [.fresh 24]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i33 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [29])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "pseudonym", .app "pk" [.fresh 24]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i34 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [94])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.fresh 24], .app "pk" [.fresh 30]]]), (⟨"A", .pub⟩, .pub "BB")]
def i35 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [64])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"eps", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 24], .fresh 25, .app "pk" [.fresh 0]], .fresh 5]), (⟨"spkDD", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i36 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [54, 96, 98])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"eps", .msg⟩, .app "sg" [.app "encp" [.app "pk" [.fresh 24], .fresh 25, .app "pk" [.fresh 0]], .fresh 5]), (⟨"spkDD", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 24]), (⟨"spkDb", .msg⟩, .app "pk" [.fresh 30]), (⟨"spkDsel", .msg⟩, .app "pk" [.fresh 30]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i37 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [100, 74])⟩
def s37 : ExecTrace := runStep transition s36 i37

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.publickeyinfrastructure.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.D_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.D_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_S.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.H_2.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "S", .app "pair" [.pub "SG", .app "decp" [.app "ver" [.sent 42, .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]]], .app "fst" [.app "snd" [.app "snd" [.sent 23]]]]]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_S.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_S.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.H_2.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.pub "S", .app "pair" [.pub "spkDs", .app "pair" [.app "decp" [.app "ver" [.sent 55, .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]], .app "fst" [.app "snd" [.app "snd" [.sent 23]]]], .app "decp" [.app "ver" [.sent 42, .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]]], .app "fst" [.app "snd" [.app "snd" [.sent 23]]]]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.BB_1.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.BB_2.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_A.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.H_5.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.H_9.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.A_1.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.environment_2.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_A.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.A_2.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanOut_S.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_S.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.ChanIn_A.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.H_5.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig aletheaD_sel_SmHh.H_9.deep bs37 (by native_decide) (by native_decide))

theorem reachable : s37.Reachable transition := r37

theorem linear : Linear TamarinDyLean.DFact s37 := linear_of_nodup s37 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s37).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s37 aletheaD_sel_SmHh.functional3.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s37))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s37 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : aletheaD_sel_SmHh.functional3 := (semantics_iff aletheaD_sel_SmHh.functional3.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s37, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s37) (by native_decide)⟩
end aletheaD_sel_SmHh.Replay
