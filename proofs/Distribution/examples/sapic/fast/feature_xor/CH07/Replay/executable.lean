-- The replay of Tamarin's trace for lemma `executable` of `examples/sapic/fast/feature-xor/CH07.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.fast.feature_xor.CH07.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.fast.feature_xor.CH07.ReplayModel

set_option tamarin.corpusLemmas true

namespace CH07.Replay
open DY Tamarin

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
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21)]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21)]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [25])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.fresh 21 : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [13])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i15 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [32])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6)]
def i16 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [35])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.2", .msg⟩, .fresh 21)]
def i17 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [37, 30])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i18 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [39])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i19 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [42])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i20 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [44])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i21 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [46])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i22 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [48])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.fresh 40, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i24 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [27, 53])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i25 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [55])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i26 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [57])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i27 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [59])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i28 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [61])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i29 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [63])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r1.1", .fresh⟩, .fresh 21), (⟨"r2.1", .msg⟩, .fresh 40), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]])]
def i30 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [65])⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.app "rh" [.app "xor" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]], .app "rot" [.fresh 9, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 21, .fresh 40]]]]]] : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i32 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [50, 70])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 9), (⟨"k.1", .fresh⟩, .fresh 6), (⟨"r2.2", .fresh⟩, .fresh 40), (⟨"r1.2", .msg⟩, .fresh 21)]
def i33 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [72])⟩
def s33 : ExecTrace := runStep transition s32 i33

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CH07.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CH07.p_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CH07.p_1_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CH07.newk_0_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CH07.newid_0_11.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CH07.p_0_111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CH07.p_1_111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CH07.p_0_1111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig CH07.Reader_0_11111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CH07.newr_0_111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig CH07.eventChallengerReader_0_1111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig CH07.outr_0_11111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 28) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig CH07.p_1_111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig CH07.p_0_1111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig CH07.Tag_0_11112.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig CH07.inr_0_111121.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig CH07.newr_0_1111211.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig CH07.eventResponsekTag_0_11112111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig CH07.eventChallengerTag_0_111121111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig CH07.eventRunningRTkrr_0_1111211111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig CH07.outrlhhkrrrotidhkrr_0_11112111111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.app "fst" [.sent 51], .app "snd" [.sent 51]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig CH07.inrx_0_111111111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig CH07.ifxlhhkrrrotidhkrr_0_1111111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig CH07.eventAlivekTag_0_11111111111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig CH07.eventResponsekReader_0_111111111111.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig CH07.eventRunningTRkrr_0_1111111111111.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig CH07.eventCommitRTkrr_0_11111111111111.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig CH07.outrhhkrrrotidhkrr_0_111111111111111.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.sent 68) _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig CH07.inrhhkrrrotidhkrr_0_111121111111.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig CH07.eventAlivekReader_0_1111211111111.deep bs33 (by native_decide) (by native_decide))

theorem reachable : s33.Reachable transition := r33

theorem linear : Linear TamarinDyLean.DFact s33 := linear_of_nodup s33 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s33).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s33 CH07.executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s33))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s33 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : CH07.executable := (semantics_iff CH07.executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s33, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s33) (by native_decide)⟩
end CH07.Replay
