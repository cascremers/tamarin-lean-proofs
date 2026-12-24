-- The replay of Tamarin's trace for lemma `stopped_reachable` of `examples/regression/trace/soundness-sapic-state-phases.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_state_phases.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_state_phases.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicStatePhases.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"s.3", .msg⟩, .fresh 7)]
def i4 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.2", .msg⟩, .fresh 10), (⟨"s.3", .msg⟩, .fresh 7)]
def i5 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.2", .msg⟩, .fresh 10), (⟨"s.3", .msg⟩, .fresh 7)]
def i6 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.2", .msg⟩, .fresh 10), (⟨"s.3", .msg⟩, .fresh 7)]
def i7 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.2", .msg⟩, .fresh 10), (⟨"lock.4", .msg⟩, .fresh 18), (⟨"s.3", .msg⟩, .fresh 7), (⟨"v.5", .msg⟩, .pub "value")]
def i8 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17, 15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.2", .msg⟩, .fresh 10), (⟨"lock.4", .msg⟩, .fresh 18), (⟨"s.3", .msg⟩, .fresh 7), (⟨"v.5", .msg⟩, .pub "value")]
def i9 : transition.Input := ⟨.rule ⟨42, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [20])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.p_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.StopLocked_0_2.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.news_0_21.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.newStateChannelchannel_0_211.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.insertsvalue_0_2111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.locks_0_21111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.lookupsasv_0_211111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SoundnessSapicStatePhases.eventStoppedv_0_2111111.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 SoundnessSapicStatePhases.stopped_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SoundnessSapicStatePhases.stopped_reachable := (semantics_iff SoundnessSapicStatePhases.stopped_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s9, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩
end SoundnessSapicStatePhases.Replay
