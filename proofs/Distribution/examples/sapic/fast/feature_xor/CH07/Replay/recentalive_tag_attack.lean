-- The replay of Tamarin's trace for lemma `recentalive_tag_attack` of `examples/sapic/fast/feature-xor/CH07.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.fast.feature_xor.CH07.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.fast.feature_xor.CH07.ReplayModel

set_option tamarin.corpusLemmas true

namespace CH07.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "zero" [] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := []
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 8)]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i10 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.2", .msg⟩, .app "zero" [])]
def i11 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22, 1])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r2.2", .fresh⟩, .fresh 25), (⟨"r1.2", .msg⟩, .app "zero" [])]
def i12 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r2.2", .fresh⟩, .fresh 25), (⟨"r1.2", .msg⟩, .app "zero" [])]
def i13 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [27])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r2.2", .fresh⟩, .fresh 25), (⟨"r1.2", .msg⟩, .app "zero" [])]
def i14 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [29])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r2.2", .fresh⟩, .fresh 25), (⟨"r1.2", .msg⟩, .app "zero" [])]
def i15 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [31])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r2.2", .fresh⟩, .fresh 25), (⟨"r1.2", .msg⟩, .app "zero" [])]
def i16 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [33])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i17 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [15])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i18 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [38])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8)]
def i19 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [40])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.1", .fresh⟩, .fresh 44)]
def i20 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [43])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.1", .fresh⟩, .fresh 44)]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [46])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.1", .fresh⟩, .fresh 44)]
def i22 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [48])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.app "xor" [.fresh 44, .fresh 25], .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 8, .fresh 25]], .app "rot" [.fresh 11, .app "h" [.app "xor" [.fresh 8, .fresh 25]]]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.1", .fresh⟩, .fresh 44), (⟨"r2.1", .msg⟩, .app "xor" [.fresh 44, .fresh 25]), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 8, .fresh 25]], .app "rot" [.fresh 11, .app "h" [.app "xor" [.fresh 8, .fresh 25]]]]])]
def i24 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [50, 53])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.1", .fresh⟩, .fresh 44), (⟨"r2.1", .msg⟩, .app "xor" [.fresh 44, .fresh 25]), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 8, .fresh 25]], .app "rot" [.fresh 11, .app "h" [.app "xor" [.fresh 8, .fresh 25]]]]])]
def i25 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [55])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"id.1", .fresh⟩, .fresh 11), (⟨"k.1", .fresh⟩, .fresh 8), (⟨"r1.1", .fresh⟩, .fresh 44), (⟨"r2.1", .msg⟩, .app "xor" [.fresh 44, .fresh 25]), (⟨"x.1", .msg⟩, .app "lh" [.app "xor" [.app "h" [.app "xor" [.fresh 8, .fresh 25]], .app "rot" [.fresh 11, .app "h" [.app "xor" [.fresh 8, .fresh 25]]]]])]
def i26 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [57])⟩
def s26 : ExecTrace := runStep transition s25 i26

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "zero" []) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CH07.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CH07.p_0_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CH07.p_1_.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CH07.newk_0_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CH07.newid_0_11.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CH07.p_0_111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CH07.p_1_111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig CH07.p_0_1111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CH07.Tag_0_11112.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig CH07.inr_0_111121.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig CH07.newr_0_1111211.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig CH07.eventResponsekTag_0_11112111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig CH07.eventChallengerTag_0_111121111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig CH07.eventRunningRTkrr_0_1111211111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig CH07.outrlhhkrrrotidhkrr_0_11112111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig CH07.p_1_111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig CH07.p_0_1111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig CH07.Reader_0_11111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig CH07.newr_0_111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig CH07.eventChallengerReader_0_1111111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig CH07.outr_0_11111111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.app "xor" [.app "fst" [.sent 36], .sent 51], .app "snd" [.sent 36]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig CH07.inrx_0_111111111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig CH07.ifxlhhkrrrotidhkrr_0_1111111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig CH07.eventAlivekTag_0_11111111111.deep bs26 (by native_decide) (by native_decide))

theorem reachable : s26.Reachable transition := r26

theorem linear : Linear TamarinDyLean.DFact s26 := linear_of_nodup s26 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s26).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s26 CH07.recentalive_tag_attack.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s26))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s26 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : CH07.recentalive_tag_attack := (semantics_iff CH07.recentalive_tag_attack.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s26, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s26) (by native_decide)⟩
end CH07.Replay
