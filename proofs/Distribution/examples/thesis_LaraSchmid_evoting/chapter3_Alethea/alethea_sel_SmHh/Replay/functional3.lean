-- The replay of Tamarin's trace for lemma `functional3` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_sel_SmHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_SmHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_SmHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace alethea_sel_SmHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "S")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 9), (⟨"X", .pub⟩, .pub "D1")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 14), (⟨"X", .pub⟩, .pub "D2")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"eskD1", .fresh⟩, .fresh 9), (⟨"eskD2", .fresh⟩, .fresh 14), (⟨"skS", .fresh⟩, .fresh 4)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6, 11, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [23, 3])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i8 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [29, 1])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [32])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [34])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i11 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [34])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [34])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "aenc" [.pub "?x", .app "pk" [.fresh 9]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"eskD", .fresh⟩, .fresh 9), (⟨"pkS", .msg⟩, .app "pk" [.fresh 4]), (⟨"x", .msg⟩, .pub "?x"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [20, 43])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "aenc" [.pub "?x.1", .app "pk" [.fresh 14]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"eskD", .fresh⟩, .fresh 14), (⟨"pkS", .msg⟩, .app "pk" [.fresh 4]), (⟨"x", .msg⟩, .pub "?x.1"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2"), (⟨"S", .pub⟩, .pub "S")]
def i16 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [21, 47])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [45])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i18 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [51])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i19 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [30])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i20 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [55])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i21 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [55])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i22 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [22, 60])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"E", .pub⟩, .pub "E")]
def i23 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [24, 63])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i24 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [65])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "2"), (⟨"A", .pub⟩, .pub "E")]
def i25 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [67])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"r", .msg⟩, .pub "2"), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"E", .pub⟩, .pub "E"), (⟨"S", .pub⟩, .pub "S")]
def i26 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [62, 41, 70])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i27 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [55])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i28 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [25, 53, 73])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1")]
def i29 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [75, 37])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i30 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [49])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"A", .pub⟩, .pub "D2"), (⟨"B", .pub⟩, .pub "H2")]
def i31 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [78])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i32 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [26, 80, 58])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"spkDD", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]]), (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"spkDsel", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D2"), (⟨"H", .pub⟩, .pub "H2")]
def i33 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [82, 39])⟩
def s33 : ExecTrace := runStep transition s32 i33

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "S", .app "pair" [.pub "SG", .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "S", .app "pair" [.pub "spkDs", .app "pair" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .pub "?x"]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .pub "?x.1"]]]]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.publickeyinfrastructure.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.BB_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.BB_2.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanOut_A.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "S", .app "aenc" [.pub "?x", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 27]]]]]]]]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.D_1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "S", .app "aenc" [.pub "?x.1", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 27]]]]]]]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.D_1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanOut_S.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_S.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanOut_A.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.A_1.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.environment_2.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanOut_A.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.A_2.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_A.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.H_5.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.H_9.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanOut_S.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.ChanIn_S.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.H_5.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig alethea_sel_SmHh.H_9.deep bs33 (by native_decide) (by native_decide))

theorem reachable : s33.Reachable transition := r33

theorem linear : Linear TamarinDyLean.DFact s33 := linear_of_nodup s33 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s33).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s33 alethea_sel_SmHh.functional3.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s33))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s33 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : alethea_sel_SmHh.functional3 := (semantics_iff alethea_sel_SmHh.functional3.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s33, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s33) (by native_decide)⟩
end alethea_sel_SmHh.Replay
