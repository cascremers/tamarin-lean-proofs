-- The replay of Tamarin's trace for lemma `accept2` of `examples/sapic/fast/feature-secret-channel/secret-channel.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.ReplayModel

set_option tamarin.corpusLemmas true

namespace ChannelsTestOne.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skP1.1", .msg⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [15])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [21])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [27])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5), (⟨"x.2", .msg⟩, .fresh 2)]
def i12 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [19, 29])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [30, 33])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [35])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5), (⟨"x.2", .msg⟩, .fresh 5)]
def i15 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [16, 37])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5), (⟨"x.2", .msg⟩, .fresh 5)]
def i16 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [40])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5), (⟨"x.2", .msg⟩, .fresh 5)]
def i17 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [43])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5), (⟨"x.2", .msg⟩, .fresh 5)]
def i18 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [45])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "sign" [.pub "test", .fresh 5] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i20 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [22, 50])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"c1.1", .msg⟩, .fresh 8), (⟨"c2.1", .msg⟩, .fresh 11), (⟨"skP1.1", .msg⟩, .fresh 2), (⟨"skP2.1", .msg⟩, .fresh 5)]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [52])⟩
def s21 : ExecTrace := runStep transition s20 i21

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig ChannelsTestOne.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig ChannelsTestOne.newskP_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig ChannelsTestOne.newskP_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig ChannelsTestOne.newc_0_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig ChannelsTestOne.newc_0_111.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig ChannelsTestOne.p_0_1111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig ChannelsTestOne.p_0_11111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig ChannelsTestOne.p_0_111111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig ChannelsTestOne.p_0_1111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig ChannelsTestOne.eventSecretskP_0_11111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig ChannelsTestOne.outcskP_0_111111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig ChannelsTestOne.incx_0_111112.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig ChannelsTestOne.outcskP_1_111111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig ChannelsTestOne.outcskP_0_1111111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig ChannelsTestOne.incx_0_11112.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig ChannelsTestOne.incx_1_11112.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig ChannelsTestOne.eventReceivedx_0_111121.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig ChannelsTestOne.outsigntestx_0_1111211.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 48) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig ChannelsTestOne.insigntestskP_0_1111112.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig ChannelsTestOne.eventAcceptskP_0_11111121.deep bs21 (by native_decide) (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear TamarinDyLean.DFact s21 := linear_of_nodup s21 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s21).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s21 ChannelsTestOne.accept2.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s21))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s21 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : ChannelsTestOne.accept2 := (semantics_iff ChannelsTestOne.accept2.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s21, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s21) (by native_decide)⟩
end ChannelsTestOne.Replay
