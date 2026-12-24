import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.AletheaVotingSmHh
import TamarinDyLean.Replay.Semantics

#tamarin_dylean alethea_vot_SmHh.deep as alethea_vot_SmHh.Replay

namespace alethea_vot_SmHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base

/-- publickeyinfrastructure in the two-voter execution. -/
def bs1 : TamarinDyLean.Replay.Bindings :=
  [(⟨"X", .pub⟩, .pub "S"),
   (⟨"skX", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1
  (TamarinDyLean.Replay.wf sig publickeyinfrastructure.deep bs1 (by decide +kernel) (by native_decide))

/-- Setup in the two-voter execution. -/
def bs2 : TamarinDyLean.Replay.Bindings :=
  [(⟨"v1", .pub⟩, .pub "vote1"),
   (⟨"v2", .pub⟩, .pub "vote2"),
   (⟨"skS", .fresh⟩, .fresh 0),
   (⟨"x1", .fresh⟩, .fresh 5),
   (⟨"x2", .fresh⟩, .fresh 6)]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2
  (TamarinDyLean.Replay.wf sig Setup.deep bs2 (by decide +kernel) (by native_decide))

/-- ChanOut_A in the two-voter execution. -/
def bs3 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "BB"),
   (⟨"x", .msg⟩, .app "pair" [.pub "spkDSG", .app "union" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 6]]]]])]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [14])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (TamarinDyLean.Replay.wf sig ChanOut_A.deep bs3 (by decide +kernel) (by native_decide))

/-- H_1 in the two-voter execution. -/
def bs4 : TamarinDyLean.Replay.Bindings :=
  [(⟨"H", .pub⟩, .pub "H1"),
   (⟨"D", .pub⟩, .pub "D1"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"v", .pub⟩, .pub "vote1")]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4
  (TamarinDyLean.Replay.wf sig H_1.deep bs4 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the two-voter execution. -/
def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "H1"),
   (⟨"B", .pub⟩, .pub "D1"),
   (⟨"x", .msg⟩, .pub "vote1")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [21])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs5 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the two-voter execution. -/
def bs6 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "H1"),
   (⟨"B", .pub⟩, .pub "D1"),
   (⟨"x", .msg⟩, .pub "vote1")]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [23])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs6 (by decide +kernel) (by native_decide))

/-- D_1 in the two-voter execution. -/
def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"D", .pub⟩, .pub "D1"),
   (⟨"H", .pub⟩, .pub "H1"),
   (⟨"S", .pub⟩, .pub "S"),
   (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]),
   (⟨"x", .fresh⟩, .fresh 5),
   (⟨"v", .msg⟩, .pub "vote1"),
   (⟨"r", .fresh⟩, .fresh 26)]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [10, 25])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7
  (TamarinDyLean.Replay.wf sig D_1.deep bs7 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the two-voter execution. -/
def bs8 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "D1"),
   (⟨"B", .pub⟩, .pub "H1"),
   (⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]])]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [28])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs8 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the two-voter execution. -/
def bs9 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "D1"),
   (⟨"B", .pub⟩, .pub "H1"),
   (⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]])]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [30])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs9 (by decide +kernel) (by native_decide))

/-- H_2 in the two-voter execution. -/
def bs10 : TamarinDyLean.Replay.Bindings :=
  [(⟨"H", .pub⟩, .pub "H1"),
   (⟨"S", .pub⟩, .pub "S"),
   (⟨"D", .pub⟩, .pub "D1"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"v", .pub⟩, .pub "vote1"),
   (⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]])]
def i10 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20, 32])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10
  (TamarinDyLean.Replay.wf sig H_2.deep bs10 (by decide +kernel) (by native_decide))

/-- H_1 in the two-voter execution. -/
def bs11 : TamarinDyLean.Replay.Bindings :=
  [(⟨"H", .pub⟩, .pub "H2"),
   (⟨"D", .pub⟩, .pub "D2"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"v", .pub⟩, .pub "vote2")]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [9])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11
  (TamarinDyLean.Replay.wf sig H_1.deep bs11 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the two-voter execution. -/
def bs12 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "H2"),
   (⟨"B", .pub⟩, .pub "D2"),
   (⟨"x", .msg⟩, .pub "vote2")]
def i12 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [38])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs12 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the two-voter execution. -/
def bs13 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "H2"),
   (⟨"B", .pub⟩, .pub "D2"),
   (⟨"x", .msg⟩, .pub "vote2")]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [40])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs13 (by decide +kernel) (by native_decide))

/-- D_1 in the two-voter execution. -/
def bs14 : TamarinDyLean.Replay.Bindings :=
  [(⟨"D", .pub⟩, .pub "D2"),
   (⟨"H", .pub⟩, .pub "H2"),
   (⟨"S", .pub⟩, .pub "S"),
   (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]),
   (⟨"x", .fresh⟩, .fresh 6),
   (⟨"v", .msg⟩, .pub "vote2"),
   (⟨"r", .fresh⟩, .fresh 43)]
def i14 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [11, 42])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14
  (TamarinDyLean.Replay.wf sig D_1.deep bs14 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the two-voter execution. -/
def bs15 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "D2"),
   (⟨"B", .pub⟩, .pub "H2"),
   (⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]])]
def i15 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [45])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs15 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the two-voter execution. -/
def bs16 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "D2"),
   (⟨"B", .pub⟩, .pub "H2"),
   (⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]])]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [47])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs16 (by decide +kernel) (by native_decide))

/-- H_2 in the two-voter execution. -/
def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"H", .pub⟩, .pub "H2"),
   (⟨"S", .pub⟩, .pub "S"),
   (⟨"D", .pub⟩, .pub "D2"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"v", .pub⟩, .pub "vote2"),
   (⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]])]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [37, 49])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17
  (TamarinDyLean.Replay.wf sig H_2.deep bs17 (by decide +kernel) (by native_decide))

def i18 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "b", .app "union" [.app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18
  (Deriv.sound sig s17 (.app "pair" [.pub "S", .app "pair" [.pub "b", .app "union" [.sent 35, .sent 52]]]) _ (by native_decide))

def i19 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "union" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19
  (Deriv.sound sig s18 (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "union" [.app "ver" [.sent 35, .elem (.app "snd" [.app "snd" [.sent 18]]) (.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 5]]])], .app "ver" [.sent 52, .elem (.app "snd" [.app "snd" [.sent 18]]) (.app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 6]]])]]]]) _ (by native_decide))

def i20 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "v", .app "union" [.pub "vote1", .pub "vote2"]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20
  (Deriv.sound sig s19 (.app "pair" [.pub "S", .app "pair" [.pub "v", .app "union" [.pub "vote1", .pub "vote2"]]]) _ (by native_decide))

def i21 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .app "zkp" [.app "pair" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]], .app "pair" [.pub "vote1", .pub "vote2"], .fresh 0]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21
  (Deriv.sound sig s20 (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .app "zkp" [.app "pair" [.app "ver" [.sent 35, .elem (.app "snd" [.app "snd" [.sent 18]]) (.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 5]]])], .app "ver" [.sent 52, .elem (.app "snd" [.app "snd" [.sent 18]]) (.app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 6]]])]], .app "pair" [.pub "vote1", .pub "vote2"], .app "fst" [.app "snd" [.sent 15]]]]]) _ (by native_decide))

/-- BB in the two-voter execution. -/
def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"BB", .pub⟩, .pub "BB"),
   (⟨"S", .pub⟩, .pub "S"),
   (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 5]]]),
   (⟨"spkDb", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 6]]]),
   (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]]),
   (⟨"bbb", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]),
   (⟨"bPrimea", .msg⟩, .app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]]),
   (⟨"bPrimeb", .msg⟩, .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]),
   (⟨"va", .pub⟩, .pub "vote1"),
   (⟨"vb", .pub⟩, .pub "vote2"),
   (⟨"p", .msg⟩, .app "zkp" [.app "pair" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]], .app "pair" [.pub "vote1", .pub "vote2"], .fresh 0])]
def i22 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [13, 54, 56, 58, 60])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22
  (TamarinDyLean.Replay.wf sig BB.deep bs22 (by decide +kernel) (by native_decide))

/-- ChanOut_A in the two-voter execution. -/
def bs23 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "union" [.app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i23 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [62])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23
  (TamarinDyLean.Replay.wf sig ChanOut_A.deep bs23 (by decide +kernel) (by native_decide))

/-- ChanOut_A in the two-voter execution. -/
def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "union" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i24 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [63])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24
  (TamarinDyLean.Replay.wf sig ChanOut_A.deep bs24 (by decide +kernel) (by native_decide))

/-- ChanOut_A in the two-voter execution. -/
def bs25 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "v", .app "union" [.pub "vote1", .pub "vote2"]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i25 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [64])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition := reachable_step r24 i25
  (TamarinDyLean.Replay.wf sig ChanOut_A.deep bs25 (by decide +kernel) (by native_decide))

/-- ChanOut_A in the two-voter execution. -/
def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "pair" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]], .app "pair" [.pub "vote1", .pub "vote2"], .fresh 0]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i26 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [65])⟩
def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition := reachable_step r25 i26
  (TamarinDyLean.Replay.wf sig ChanOut_A.deep bs26 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs27 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "union" [.app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i27 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [67])⟩
def s27 : ExecTrace := runStep transition s26 i27
theorem r27 : s27.Reachable transition := reachable_step r26 i27
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs27 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs28 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "union" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i28 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [70])⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r28 : s28.Reachable transition := reachable_step r27 i28
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs28 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "v", .app "union" [.pub "vote1", .pub "vote2"]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i29 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [73])⟩
def s29 : ExecTrace := runStep transition s28 i29
theorem r29 : s29.Reachable transition := reachable_step r28 i29
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs29 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs30 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "pair" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]], .app "pair" [.pub "vote1", .pub "vote2"], .fresh 0]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i30 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [76])⟩
def s30 : ExecTrace := runStep transition s29 i30
theorem r30 : s30.Reachable transition := reachable_step r29 i30
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs30 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs31 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "spkDSG", .app "union" [.app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "pk" [.app "h" [.app "pair" [.pub "H2", .fresh 6]]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i31 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [17])⟩
def s31 : ExecTrace := runStep transition s30 i31
theorem r31 : s31.Reachable transition := reachable_step r30 i31
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs31 (by decide +kernel) (by native_decide))

/-- A_1 in the two-voter execution. -/
def bs32 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "A"),
   (⟨"S", .pub⟩, .pub "S"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]),
   (⟨"bPrimea", .msg⟩, .app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]]),
   (⟨"sskDa", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 5]]),
   (⟨"bPrimeb", .msg⟩, .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]),
   (⟨"sskDb", .msg⟩, .app "h" [.app "pair" [.pub "H2", .fresh 6]]),
   (⟨"va", .pub⟩, .pub "vote1"),
   (⟨"vb", .pub⟩, .pub "vote2"),
   (⟨"p", .msg⟩, .app "zkp" [.app "pair" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]]], .app "pair" [.pub "vote1", .pub "vote2"], .fresh 0])]
def i32 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [12, 79, 81, 83, 85, 87])⟩
def s32 : ExecTrace := runStep transition s31 i32
theorem r32 : s32.Reachable transition := reachable_step r31 i32
  (TamarinDyLean.Replay.wf sig A_1.deep bs32 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs33 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "union" [.app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i33 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [67])⟩
def s33 : ExecTrace := runStep transition s32 i33
theorem r33 : s33.Reachable transition := reachable_step r32 i33
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs33 (by decide +kernel) (by native_decide))

/-- H_3 in the two-voter execution. -/
def bs34 : TamarinDyLean.Replay.Bindings :=
  [(⟨"H", .pub⟩, .pub "H1"),
   (⟨"D", .pub⟩, .pub "D1"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"v", .pub⟩, .pub "vote1"),
   (⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]]),
   (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]]),
   (⟨"bbb", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]])]
def i34 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [34, 90])⟩
def s34 : ExecTrace := runStep transition s33 i34
theorem r34 : s34.Reachable transition := reachable_step r33 i34
  (TamarinDyLean.Replay.wf sig H_3.deep bs34 (by decide +kernel) (by native_decide))

/-- ChanIn_A in the two-voter execution. -/
def bs35 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "union" [.app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]], .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]]]),
   (⟨"A", .pub⟩, .pub "BB")]
def i35 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [67])⟩
def s35 : ExecTrace := runStep transition s34 i35
theorem r35 : s35.Reachable transition := reachable_step r34 i35
  (TamarinDyLean.Replay.wf sig ChanIn_A.deep bs35 (by decide +kernel) (by native_decide))

/-- H_3 in the two-voter execution. -/
def bs36 : TamarinDyLean.Replay.Bindings :=
  [(⟨"H", .pub⟩, .pub "H2"),
   (⟨"D", .pub⟩, .pub "D2"),
   (⟨"BB", .pub⟩, .pub "BB"),
   (⟨"v", .pub⟩, .pub "vote2"),
   (⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]]),
   (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "vote1", .fresh 26, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H1", .fresh 5]]]),
   (⟨"bbb", .msg⟩, .app "sg" [.app "encp" [.pub "vote2", .fresh 43, .app "pk" [.fresh 0]], .app "h" [.app "pair" [.pub "H2", .fresh 6]]])]
def i36 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [51, 93])⟩
def s36 : ExecTrace := runStep transition s35 i36
theorem r36 : s36.Reachable transition := reachable_step r35 i36
  (TamarinDyLean.Replay.wf sig H_3.deep bs36 (by decide +kernel) (by native_decide))

#tamarin_model_correspondence

theorem functional_proof : functional := by
  apply (semantics_iff functional.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s36, r36, linear_of_nodup s36 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s36) (by native_decide)⟩

end alethea_vot_SmHh.Replay
