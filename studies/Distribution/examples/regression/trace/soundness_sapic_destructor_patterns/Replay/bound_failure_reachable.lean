-- The replay of Tamarin's trace for lemma `bound_failure_reachable` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicDestructorPatterns.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨106, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"x.11", .msg⟩, .fresh 7)]
def i4 : transition.Input := ⟨.rule ⟨107, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x.11", .msg⟩, .fresh 7)]
def i5 : transition.Input := ⟨.rule ⟨108, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x.11", .msg⟩, .fresh 7), (⟨"x.12", .msg⟩, .app "pair" [.pub "tag", .pub "other"]), (⟨"y.12", .msg⟩, .app "guard" [])]
def i6 : transition.Input := ⟨.rule ⟨109, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"destructor.23", .msg⟩, .app "pair" [.pub "tag", .pub "other"]), (⟨"x.11", .msg⟩, .fresh 7)]
def i7 : transition.Input := ⟨.rule ⟨113, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x.11", .msg⟩, .fresh 7)]
def i8 : transition.Input := ⟨.rule ⟨116, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.p_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.BoundFail_0_2.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.newx_0_21.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.lettagxoverlapctagotherguard_0_211.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.lettagxoverlapctagotherguard_1_211.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.lettagxoverlapctagotherguard_5_211.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorPatterns.eventFailureBoundFail_0_2112.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 SoundnessSapicDestructorPatterns.bound_failure_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SoundnessSapicDestructorPatterns.bound_failure_reachable := (semantics_iff SoundnessSapicDestructorPatterns.bound_failure_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end SoundnessSapicDestructorPatterns.Replay
