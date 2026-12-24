import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicSshForwarding
import TamarinDyLean.Replay.Semantics

#tamarin_dylean SSH.deep as SSH.Replay

namespace SSH.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base

/-- Init in the honest SSH handshake. -/
def bs1 : TamarinDyLean.Replay.Bindings :=
  []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1
  (TamarinDyLean.Replay.wf sig Init.deep bs1 (by decide +kernel) (by native_decide))

/-- newremotechannel_0_ in the honest SSH handshake. -/
def bs2 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2
  (TamarinDyLean.Replay.wf sig newremotechannel_0_.deep bs2 (by decide +kernel) (by native_decide))

/-- p_0_1 in the honest SSH handshake. -/
def bs3 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (TamarinDyLean.Replay.wf sig p_0_1.deep bs3 (by decide +kernel) (by native_decide))

/-- p_1_1 in the honest SSH handshake. -/
def bs4 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4
  (TamarinDyLean.Replay.wf sig p_1_1.deep bs4 (by decide +kernel) (by native_decide))

/-- newskS_0_11 in the honest SSH handshake. -/
def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5
  (TamarinDyLean.Replay.wf sig newskS_0_11.deep bs5 (by decide +kernel) (by native_decide))

/-- eventKeyskS_0_111 in the honest SSH handshake. -/
def bs6 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6
  (TamarinDyLean.Replay.wf sig eventKeyskS_0_111.deep bs6 (by decide +kernel) (by native_decide))

/-- outpkskS_0_1111 in the honest SSH handshake. -/
def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7
  (TamarinDyLean.Replay.wf sig outpkskS_0_1111.deep bs7 (by decide +kernel) (by native_decide))

/-- p_0_11111 in the honest SSH handshake. -/
def bs8 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8
  (TamarinDyLean.Replay.wf sig p_0_11111.deep bs8 (by decide +kernel) (by native_decide))

/-- p_1_11111 in the honest SSH handshake. -/
def bs9 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9
  (TamarinDyLean.Replay.wf sig p_1_11111.deep bs9 (by decide +kernel) (by native_decide))

/-- newskP_0_111111 in the honest SSH handshake. -/
def bs10 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"skP.1", .fresh⟩, .fresh 21)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10
  (TamarinDyLean.Replay.wf sig newskP_0_111111.deep bs10 (by decide +kernel) (by native_decide))

/-- eventKeyskP_0_1111111 in the honest SSH handshake. -/
def bs11 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11
  (TamarinDyLean.Replay.wf sig eventKeyskP_0_1111111.deep bs11 (by decide +kernel) (by native_decide))

/-- outpkskP_0_11111111 in the honest SSH handshake. -/
def bs12 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [25])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12
  (TamarinDyLean.Replay.wf sig outpkskP_0_11111111.deep bs12 (by decide +kernel) (by native_decide))

/-- p_0_111111111 in the honest SSH handshake. -/
def bs13 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i13 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [27])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13
  (TamarinDyLean.Replay.wf sig p_0_111111111.deep bs13 (by decide +kernel) (by native_decide))

/-- p_1_111111111 in the honest SSH handshake. -/
def bs14 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i14 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [30])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14
  (TamarinDyLean.Replay.wf sig p_1_111111111.deep bs14 (by decide +kernel) (by native_decide))

/-- p_0_1111111111 in the honest SSH handshake. -/
def bs15 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i15 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [32])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15
  (TamarinDyLean.Replay.wf sig p_0_1111111111.deep bs15 (by decide +kernel) (by native_decide))

/-- p_0_11111111111 in the honest SSH handshake. -/
def bs16 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i16 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [34])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16
  (TamarinDyLean.Replay.wf sig p_0_11111111111.deep bs16 (by decide +kernel) (by native_decide))

/-- PpkskSskPpkskP_0_111111111111 in the honest SSH handshake. -/
def bs17 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i17 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [37])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17
  (TamarinDyLean.Replay.wf sig PpkskSskPpkskP_0_111111111111.deep bs17 (by decide +kernel) (by native_decide))

/-- newa_0_1111111111111 in the honest SSH handshake. -/
def bs18 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"a.1", .fresh⟩, .fresh 41)]
def i18 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [40])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18
  (TamarinDyLean.Replay.wf sig newa_0_1111111111111.deep bs18 (by decide +kernel) (by native_decide))

/-- eventSharea_0_11111111111111 in the honest SSH handshake. -/
def bs19 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i19 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [43])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19
  (TamarinDyLean.Replay.wf sig eventSharea_0_11111111111111.deep bs19 (by decide +kernel) (by native_decide))

/-- eventHonnestga_0_111111111111111 in the honest SSH handshake. -/
def bs20 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i20 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [45])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20
  (TamarinDyLean.Replay.wf sig eventHonnestga_0_111111111111111.deep bs20 (by decide +kernel) (by native_decide))

/-- outga_0_1111111111111111 in the honest SSH handshake. -/
def bs21 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i21 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [47])⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21
  (TamarinDyLean.Replay.wf sig outga_0_1111111111111111.deep bs21 (by decide +kernel) (by native_decide))

def i22 : transition.Input :=
  ⟨.isend, (.app "exp" [.pub "g", .fresh 41] : GTerm).eval sig⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22
  (Deriv.sound sig s21 (.sent 50) _ (by native_decide))

/-- SskSpkskSpkskPremotechannel_0_111111111112 in the honest SSH handshake. -/
def bs23 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9)]
def i23 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [38])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23
  (TamarinDyLean.Replay.wf sig SskSpkskSpkskPremotechannel_0_111111111112.deep bs23 (by decide +kernel) (by native_decide))

/-- inA_0_1111111111121 in the honest SSH handshake. -/
def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i24 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [54, 52])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24
  (TamarinDyLean.Replay.wf sig inA_0_1111111111121.deep bs24 (by decide +kernel) (by native_decide))

/-- newb_0_11111111111211 in the honest SSH handshake. -/
def bs25 : TamarinDyLean.Replay.Bindings :=
  [(⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"b.1", .fresh⟩, .fresh 57)]
def i25 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [56])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition := reachable_step r24 i25
  (TamarinDyLean.Replay.wf sig newb_0_11111111111211.deep bs25 (by decide +kernel) (by native_decide))

/-- eventShareb_0_111111111112111 in the honest SSH handshake. -/
def bs26 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i26 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [59])⟩
def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition := reachable_step r25 i26
  (TamarinDyLean.Replay.wf sig eventShareb_0_111111111112111.deep bs26 (by decide +kernel) (by native_decide))

/-- eventAcceptSAgbpkskSpkskP_0_1111111111121111 in the honest SSH handshake. -/
def bs27 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i27 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [61])⟩
def s27 : ExecTrace := runStep transition s26 i27
theorem r27 : s27.Reachable transition := reachable_step r26 i27
  (TamarinDyLean.Replay.wf sig eventAcceptSAgbpkskSpkskP_0_1111111111121111.deep bs27 (by decide +kernel) (by native_decide))

/-- eventSigsignserversignhashpkskSAgbskS_0_11111111111211111 in the honest SSH handshake. -/
def bs28 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i28 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [63])⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r28 : s28.Reachable transition := reachable_step r27 i28
  (TamarinDyLean.Replay.wf sig eventSigsignserversignhashpkskSAgbskS_0_11111111111211111.deep bs28 (by decide +kernel) (by native_decide))

/-- outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111 in the honest SSH handshake. -/
def bs29 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i29 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [65])⟩
def s29 : ExecTrace := runStep transition s28 i29
theorem r29 : s29.Reachable transition := reachable_step r28 i29
  (TamarinDyLean.Replay.wf sig outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111.deep bs29 (by decide +kernel) (by native_decide))

def i30 : transition.Input :=
  ⟨.isend, (.app "pair" [.app "sign" [.app "pair" [.pub "server_sign", .app "hash" [.app "pair" [.app "pk" [.fresh 9], .app "pair" [.app "exp" [.pub "g", .fresh 41], .app "exp" [.pub "g", .fresh 57]]]]], .fresh 9], .app "pair" [.app "pk" [.fresh 9], .app "exp" [.pub "g", .fresh 57]]] : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
theorem r30 : s30.Reachable transition := reachable_step r29 i30
  (Deriv.sound sig s29 (.sent 68) _ (by native_decide))

def pairTerm1 : GTerm := .app "pair" [.app "exp" [.pub "g", .fresh 41], .app "exp" [.pub "g", .fresh 57]]
def hashTerm2 : GTerm := .app "hash" [.app "pair" [.app "pk" [.fresh 9], pairTerm1]]
def signTerm3 : GTerm := .app "sign" [.app "pair" [.pub "server_sign", hashTerm2], .fresh 9]
/-- insigpkskSB_0_11111111111111111 in the honest SSH handshake. -/
def bs31 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57])]
def i31 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [49, 70])⟩
def s31 : ExecTrace := runStep transition s30 i31
theorem r31 : s31.Reachable transition := reachable_step r30 i31
  (TamarinDyLean.Replay.wf sig insigpkskSB_0_11111111111111111.deep bs31 (by decide +kernel) (by native_decide))

/-- ifverifysigserversignhashpkskSgaBpkskStrue_0_111111111111111111 in the honest SSH handshake. -/
def bs32 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3)]
def i32 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [72])⟩
def s32 : ExecTrace := runStep transition s31 i32
theorem r32 : s32.Reachable transition := reachable_step r31 i32
  (TamarinDyLean.Replay.wf sig ifverifysigserversignhashpkskSgaBpkskStrue_0_111111111111111111.deep bs32 (by decide +kernel) (by native_decide))

/-- eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111 in the honest SSH handshake. -/
def bs33 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3)]
def i33 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [74])⟩
def s33 : ExecTrace := runStep transition s32 i33
theorem r33 : s33.Reachable transition := reachable_step r32 i33
  (TamarinDyLean.Replay.wf sig eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111.deep bs33 (by decide +kernel) (by native_decide))

/-- eventKeyPBa_0_11111111111111111111 in the honest SSH handshake. -/
def bs34 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3)]
def i34 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [76])⟩
def s34 : ExecTrace := runStep transition s33 i34
theorem r34 : s34.Reachable transition := reachable_step r33 i34
  (TamarinDyLean.Replay.wf sig eventKeyPBa_0_11111111111111111111.deep bs34 (by decide +kernel) (by native_decide))

/-- outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_111111111111111111111 in the honest SSH handshake. -/
def bs35 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3)]
def i35 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [78])⟩
def s35 : ExecTrace := runStep transition s34 i35
theorem r35 : s35.Reachable transition := reachable_step r34 i35
  (TamarinDyLean.Replay.wf sig outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_111111111111111111111.deep bs35 (by decide +kernel) (by native_decide))

def i36 : transition.Input :=
  ⟨.isend, (.app "senc" [.app "pair" [.pub "user_auth", .app "pk" [.fresh 21]], .app "kdfPtoS" [.app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 57], .fresh 41], hashTerm2]]] : GTerm).eval sig⟩
def s36 : ExecTrace := runStep transition s35 i36
theorem r36 : s36.Reachable transition := reachable_step r35 i36
  (Deriv.sound sig s35 (.sent 81) _ (by native_decide))

def pairTerm4 : GTerm := .app "pair" [.pub "user_auth", .app "pk" [.fresh 21]]
def expTerm5 : GTerm := .app "exp" [.app "exp" [.pub "g", .fresh 57], .fresh 41]
def kdfPtoSTerm6 : GTerm := .app "kdfPtoS" [.app "pair" [expTerm5, hashTerm2]]
/-- inuserauth_0_1111111111121111111 in the honest SSH handshake. -/
def bs37 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6])]
def i37 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [67, 83])⟩
def s37 : ExecTrace := runStep transition s36 i37
theorem r37 : s37.Reachable transition := reachable_step r36 i37
  (TamarinDyLean.Replay.wf sig inuserauth_0_1111111111121111111.deep bs37 (by decide +kernel) (by native_decide))

/-- letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111 in the honest SSH handshake. -/
def bs38 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i38 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [85])⟩
def s38 : ExecTrace := runStep transition s37 i38
theorem r38 : s38.Reachable transition := reachable_step r37 i38
  (TamarinDyLean.Replay.wf sig letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111.deep bs38 (by decide +kernel) (by native_decide))

/-- letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111 in the honest SSH handshake. -/
def bs39 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x.4", .msg⟩, pairTerm4),
   (⟨"x.5", .msg⟩, kdfPtoSTerm6),
   (⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i39 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [87])⟩
def s39 : ExecTrace := runStep transition s38 i39
theorem r39 : s39.Reachable transition := reachable_step r38 i39
  (TamarinDyLean.Replay.wf sig letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111.deep bs39 (by decide +kernel) (by native_decide))

/-- letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111 in the honest SSH handshake. -/
def bs40 : TamarinDyLean.Replay.Bindings :=
  [(⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i40 : transition.Input := ⟨.rule ⟨54, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [89])⟩
def s40 : ExecTrace := runStep transition s39 i40
theorem r40 : s40.Reachable transition := reachable_step r39 i40
  (TamarinDyLean.Replay.wf sig letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111.deep bs40 (by decide +kernel) (by native_decide))

/-- outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111 in the honest SSH handshake. -/
def bs41 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i41 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [91])⟩
def s41 : ExecTrace := runStep transition s40 i41
theorem r41 : s41.Reachable transition := reachable_step r40 i41
  (TamarinDyLean.Replay.wf sig outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111.deep bs41 (by decide +kernel) (by native_decide))

def i42 : transition.Input :=
  ⟨.isend, (.app "senc" [.pub "userauth_pk_ok", .app "kdfStoP" [.app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 41], .fresh 57], hashTerm2]]] : GTerm).eval sig⟩
def s42 : ExecTrace := runStep transition s41 i42
theorem r42 : s42.Reachable transition := reachable_step r41 i42
  (Deriv.sound sig s41 (.sent 94) _ (by native_decide))

def expTerm7 : GTerm := .app "exp" [.app "exp" [.pub "g", .fresh 41], .fresh 57]
def kdfStoPTerm8 : GTerm := .app "kdfStoP" [.app "pair" [expTerm7, hashTerm2]]
def sencTerm9 : GTerm := .app "senc" [.pub "userauth_pk_ok", kdfStoPTerm8]
/-- inuserauthanswer_0_1111111111111111111111 in the honest SSH handshake. -/
def bs43 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i43 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [80, 96])⟩
def s43 : ExecTrace := runStep transition s42 i43
theorem r43 : s43.Reachable transition := reachable_step r42 i43
  (TamarinDyLean.Replay.wf sig inuserauthanswer_0_1111111111111111111111.deep bs43 (by decide +kernel) (by native_decide))

/-- ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_11111111111111111111111 in the honest SSH handshake. -/
def bs44 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i44 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [98])⟩
def s44 : ExecTrace := runStep transition s43 i44
theorem r44 : s44.Reachable transition := reachable_step r43 i44
  (TamarinDyLean.Replay.wf sig ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_11111111111111111111111.deep bs44 (by decide +kernel) (by native_decide))

/-- eventSigsignsourcehashpkskSgaBskP_0_111111111111111111111111 in the honest SSH handshake. -/
def bs45 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i45 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [100])⟩
def s45 : ExecTrace := runStep transition s44 i45
theorem r45 : s45.Reachable transition := reachable_step r44 i45
  (TamarinDyLean.Replay.wf sig eventSigsignsourcehashpkskSgaBskP_0_111111111111111111111111.deep bs45 (by decide +kernel) (by native_decide))

/-- eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111111111 in the honest SSH handshake. -/
def bs46 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i46 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [102])⟩
def s46 : ExecTrace := runStep transition s45 i46
theorem r46 : s46.Reachable transition := reachable_step r45 i46
  (TamarinDyLean.Replay.wf sig eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111111111.deep bs46 (by decide +kernel) (by native_decide))

/-- outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111111111 in the honest SSH handshake. -/
def bs47 : TamarinDyLean.Replay.Bindings :=
  [(⟨"a.1", .fresh⟩, .fresh 41),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"B.1", .msg⟩, .app "exp" [.pub "g", .fresh 57]),
   (⟨"sig.1", .msg⟩, signTerm3),
   (⟨"userauth_answer.1", .msg⟩, sencTerm9)]
def i47 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs47, [104])⟩
def s47 : ExecTrace := runStep transition s46 i47
theorem r47 : s47.Reachable transition := reachable_step r46 i47
  (TamarinDyLean.Replay.wf sig outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111111111.deep bs47 (by decide +kernel) (by native_decide))

def i48 : transition.Input :=
  ⟨.isend, (.app "senc" [.app "pair" [.pub "user_answer", .app "pair" [.pub "source", .app "sign" [.app "pair" [.pub "source", hashTerm2], .fresh 21]]], kdfPtoSTerm6] : GTerm).eval sig⟩
def s48 : ExecTrace := runStep transition s47 i48
theorem r48 : s48.Reachable transition := reachable_step r47 i48
  (Deriv.sound sig s47 (.sent 107) _ (by native_decide))

def signTerm10 : GTerm := .app "sign" [.app "pair" [.pub "source", hashTerm2], .fresh 21]
def pairTerm11 : GTerm := .app "pair" [.pub "user_answer", .app "pair" [.pub "source", signTerm10]]
/-- insignans_0_1111111111121111111111 in the honest SSH handshake. -/
def bs49 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6])]
def i49 : transition.Input := ⟨.rule ⟨56, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs49, [93, 109])⟩
def s49 : ExecTrace := runStep transition s48 i49
theorem r49 : s49.Reachable transition := reachable_step r48 i49
  (TamarinDyLean.Replay.wf sig insignans_0_1111111111121111111111.deep bs49 (by decide +kernel) (by native_decide))

/-- letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111 in the honest SSH handshake. -/
def bs50 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i50 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs50, [111])⟩
def s50 : ExecTrace := runStep transition s49 i50
theorem r50 : s50.Reachable transition := reachable_step r49 i50
  (TamarinDyLean.Replay.wf sig letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111.deep bs50 (by decide +kernel) (by native_decide))

/-- letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111 in the honest SSH handshake. -/
def bs51 : TamarinDyLean.Replay.Bindings :=
  [(⟨"x.4", .msg⟩, pairTerm11),
   (⟨"x.5", .msg⟩, kdfPtoSTerm6),
   (⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i51 : transition.Input := ⟨.rule ⟨58, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs51, [113])⟩
def s51 : ExecTrace := runStep transition s50 i51
theorem r51 : s51.Reachable transition := reachable_step r50 i51
  (TamarinDyLean.Replay.wf sig letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111.deep bs51 (by decide +kernel) (by native_decide))

/-- letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111 in the honest SSH handshake. -/
def bs52 : TamarinDyLean.Replay.Bindings :=
  [(⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"sig2.2", .msg⟩, signTerm10),
   (⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41])]
def i52 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs52, [115])⟩
def s52 : ExecTrace := runStep transition s51 i52
theorem r52 : s52.Reachable transition := reachable_step r51 i52
  (TamarinDyLean.Replay.wf sig letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111.deep bs52 (by decide +kernel) (by native_decide))

/-- eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111 in the honest SSH handshake. -/
def bs53 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"sig2.2", .msg⟩, signTerm10)]
def i53 : transition.Input := ⟨.rule ⟨60, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs53, [117])⟩
def s53 : ExecTrace := runStep transition s52 i53
theorem r53 : s53.Reachable transition := reachable_step r52 i53
  (TamarinDyLean.Replay.wf sig eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111.deep bs53 (by decide +kernel) (by native_decide))

/-- ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111 in the honest SSH handshake. -/
def bs54 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"sig2.2", .msg⟩, signTerm10)]
def i54 : transition.Input := ⟨.rule ⟨61, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs54, [119])⟩
def s54 : ExecTrace := runStep transition s53 i54
theorem r54 : s54.Reachable transition := reachable_step r53 i54
  (TamarinDyLean.Replay.wf sig ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111.deep bs54 (by decide +kernel) (by native_decide))

/-- eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111 in the honest SSH handshake. -/
def bs55 : TamarinDyLean.Replay.Bindings :=
  [(⟨"b.1", .fresh⟩, .fresh 57),
   (⟨"remote.1", .fresh⟩, .fresh 2),
   (⟨"skP.1", .fresh⟩, .fresh 21),
   (⟨"skS.1", .fresh⟩, .fresh 9),
   (⟨"nestlvl.1", .msg⟩, .pub "source"),
   (⟨"signans.1", .msg⟩, .app "senc" [pairTerm11, kdfPtoSTerm6]),
   (⟨"userauth.1", .msg⟩, .app "senc" [pairTerm4, kdfPtoSTerm6]),
   (⟨"A.2", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
   (⟨"sig2.2", .msg⟩, signTerm10)]
def i55 : transition.Input := ⟨.rule ⟨63, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs55, [121])⟩
def s55 : ExecTrace := runStep transition s54 i55
theorem r55 : s55.Reachable transition := reachable_step r54 i55
  (TamarinDyLean.Replay.wf sig eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111.deep bs55 (by decide +kernel) (by native_decide))

#tamarin_model_correspondence

theorem reach_proof : reach := by
  apply (semantics_iff reach.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s55, r55, linear_of_nodup s55 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s55) (by native_decide)⟩

end SSH.Replay
