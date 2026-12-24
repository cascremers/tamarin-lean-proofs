-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHm.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.ReplayModel

set_option tamarin.corpusLemmas true

namespace aletheaDR_ShHm.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "H1", .app "pair" [.pub "D1", .pub "?v"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "S")]
def i2 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "D1")]
def i3 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 2), (⟨"sskD1", .fresh⟩, .fresh 7), (⟨"v1", .pub⟩, .pub "$v1")]
def i4 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 23), (⟨"sskD", .fresh⟩, .fresh 7), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"v", .msg⟩, .pub "?v"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i5 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkD", .app "pk" [.fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [18])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkD", .app "pk" [.fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [27])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "H1", .app "pair" [.pub "P", .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "P")]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [32])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i11 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [15, 36])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [34])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 2), (⟨"sskDa", .fresh⟩, .fresh 7), (⟨"ra", .msg⟩, .fresh 23), (⟨"va", .msg⟩, .pub "?v"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i13 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [21, 40])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [43])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .app "sg" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ballot", .msg⟩, .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]), (⟨"evidence", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .fresh 2])]
def i16 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [51])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "sg" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "S")]
def i18 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [44])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "S")]
def i19 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [56])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "S")]
def i20 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [45])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "S")]
def i21 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [61])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "?v"]), (⟨"A", .pub⟩, .pub "S")]
def i22 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [46])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "?v"]), (⟨"A", .pub⟩, .pub "S")]
def i23 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [66])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .pub "?v", .fresh 2]]), (⟨"A", .pub⟩, .pub "S")]
def i24 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [47])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .pub "?v", .fresh 2]]), (⟨"A", .pub⟩, .pub "S")]
def i25 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [71])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"Ha", .msg⟩, .pub "H1"), (⟨"bPrimea", .msg⟩, .app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .pub "?v", .fresh 2]), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 7]), (⟨"va", .msg⟩, .pub "?v"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i26 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [17, 59, 64, 69, 74])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "?v"]), (⟨"A", .pub⟩, .pub "BB")]
def i27 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [78])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "?v"]), (⟨"A", .pub⟩, .pub "BB")]
def i28 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [81])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .pub "?v", .fresh 2]]), (⟨"A", .pub⟩, .pub "BB")]
def i29 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [79])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .pub "?v", .fresh 2]]), (⟨"A", .pub⟩, .pub "BB")]
def i30 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [86])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i31 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [54])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"c", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i32 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [16, 91])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i33 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [76])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i34 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [95])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "BB")]
def i35 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [77])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "BB")]
def i36 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [100])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "?v", .fresh 23, .app "pk" [.fresh 2]], .pub "?v", .fresh 2]), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"sskDa", .msg⟩, .fresh 7), (⟨"va", .msg⟩, .pub "?v"), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i37 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [14, 98, 103, 84, 89, 30])⟩
def s37 : ExecTrace := runStep transition s36 i37

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "H1", .app "pair" [.pub "D1", .pub "?v"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.D_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "H1", .app "pair" [.pub "P", .app "snd" [.app "snd" [.sent 25]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "snd" [.app "snd" [.sent 25]]]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_IR_HP.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.P.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_IR_PS.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.S_1a.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_IR_SP.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.app "snd" [.app "snd" [.sent 25]], .app "snd" [.app "snd" [.sent 49]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.fakeEvidence.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "snd" [.app "snd" [.sent 49]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.BB.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_IR_SP.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.P_2.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanOut_A.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.ChanIn_A.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig aletheaDR_ShHm.A_1.deep bs37 (by native_decide) (by native_decide))

theorem reachable : s37.Reachable transition := r37

theorem linear : Linear TamarinDyLean.DFact s37 := linear_of_nodup s37 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s37).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s37 aletheaDR_ShHm.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s37))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s37 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : aletheaDR_ShHm.functional := (semantics_iff aletheaDR_ShHm.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s37, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s37) (by native_decide)⟩
end aletheaDR_ShHm.Replay
