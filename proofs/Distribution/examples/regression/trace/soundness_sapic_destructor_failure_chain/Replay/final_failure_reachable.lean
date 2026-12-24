-- The replay of Tamarin's trace for lemma `final_failure_reachable` of `examples/regression/trace/soundness-sapic-destructor-failure-chain.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_destructor_failure_chain.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_destructor_failure_chain.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicDestructorFailureChain.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?z" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3, 1])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [9])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i7 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i8 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i9 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [15])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i10 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [17])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i11 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i12 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [21])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i13 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [23])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i14 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [25])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i15 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [27])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i16 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [29])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i17 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [31])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i18 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [33])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i19 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [35])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"z.1", .msg⟩, .pub "?z")]
def i20 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [37])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?z") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.inz_0_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_12.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_12.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_122.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_122.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_1222.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_1222.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_12222.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_12222.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_122222.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_122222.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_1222222.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_1222222.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_0_12222222.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.lettagadz_2_12222222.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorFailureChain.eventDone_0_122222222.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 SoundnessSapicDestructorFailureChain.final_failure_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SoundnessSapicDestructorFailureChain.final_failure_reachable := (semantics_iff SoundnessSapicDestructorFailureChain.final_failure_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s20, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s20) (by native_decide)⟩
end SoundnessSapicDestructorFailureChain.Replay
