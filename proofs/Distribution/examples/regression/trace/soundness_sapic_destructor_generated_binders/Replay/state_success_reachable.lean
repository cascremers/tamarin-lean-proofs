-- The replay of Tamarin's trace for lemma `state_success_reachable` of `examples/regression/trace/soundness-sapic-destructor-generated-binders.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicDestructorGeneratedBinders.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.5", .msg⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2), (⟨"StateChannel.6", .msg⟩, .fresh 17)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2), (⟨"StateChannel.6", .msg⟩, .fresh 17)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [19])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2), (⟨"StateChannel.6", .msg⟩, .fresh 17)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [21])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.2", .msg⟩, .pub "tag"), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2), (⟨"StateChannel.6", .msg⟩, .fresh 17), (⟨"x.2", .msg⟩, .pub "ok")]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2), (⟨"StateChannel.6", .msg⟩, .fresh 17), (⟨"y.1", .msg⟩, .pub "ok")]
def i11 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [26])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"StateChannel.3", .msg⟩, .fresh 8), (⟨"StateChannel.4", .msg⟩, .fresh 5), (⟨"StateChannel.5", .msg⟩, .fresh 2), (⟨"StateChannel.6", .msg⟩, .fresh 17), (⟨"y.1", .msg⟩, .pub "ok")]
def i12 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.newStateChannelchannel_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.newStateChannelchannel_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.newStateChannelchannel_0_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.p_0_111.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.newStateChannel_0_1111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.newStateChannelchannel_0_11111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.insertStateChannelvalue_0_111111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.letydoktag_0_1111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.letydoktag_1_1111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.letydoktag_3_1111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorGeneratedBinders.eventSuccessstatey_0_11111111.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 SoundnessSapicDestructorGeneratedBinders.state_success_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SoundnessSapicDestructorGeneratedBinders.state_success_reachable := (semantics_iff SoundnessSapicDestructorGeneratedBinders.state_success_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s12, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s12) (by native_decide)⟩
end SoundnessSapicDestructorGeneratedBinders.Replay
