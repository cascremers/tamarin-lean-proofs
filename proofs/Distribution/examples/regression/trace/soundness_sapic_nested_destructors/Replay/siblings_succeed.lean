-- The replay of Tamarin's trace for lemma `siblings_succeed` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_nested_destructors.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicNestedDestructors.Replay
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
def bs4 : TamarinDyLean.Replay.Bindings := []
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := []
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := []
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := []
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [15])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := []
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := []
def i9 : transition.Input := ⟨.rule ⟨76, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [22])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := []
def i10 : transition.Input := ⟨.rule ⟨77, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x.10", .msg⟩, .pub "a")]
def i11 : transition.Input := ⟨.rule ⟨78, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [26])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"destructor.25", .msg⟩, .pub "a")]
def i12 : transition.Input := ⟨.rule ⟨81, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"destructor.25", .msg⟩, .pub "a"), (⟨"x.10", .msg⟩, .pub "b")]
def i13 : transition.Input := ⟨.rule ⟨84, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [30])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"destructor.25", .msg⟩, .pub "a"), (⟨"destructor.26", .msg⟩, .pub "b")]
def i14 : transition.Input := ⟨.rule ⟨86, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"destructor.25", .msg⟩, .pub "a"), (⟨"destructor.26", .msg⟩, .pub "b"), (⟨"x.5", .msg⟩, .app "pair" [.pub "a", .pub "b"])]
def i15 : transition.Input := ⟨.rule ⟨88, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [34])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x.5", .msg⟩, .app "pair" [.pub "a", .pub "b"])]
def i16 : transition.Input := ⟨.rule ⟨90, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [36])⟩
def s16 : ExecTrace := runStep transition s15 i16

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_111.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_1111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_11111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.p_0_111111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.Siblings_0_1111112.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.letxdcadcb_0_11111121.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.letxdcadcb_1_11111121.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.letxdcadcb_4_11111121.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.letxdcadcb_7_11111121.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.letxdcadcb_9_11111121.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.letxdcadcb_11_11111121.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SoundnessSapicNestedDestructors.eventResultsiblingsx_0_111111211.deep bs16 (by native_decide) (by native_decide))

theorem reachable : s16.Reachable transition := r16

theorem linear : Linear TamarinDyLean.DFact s16 := linear_of_nodup s16 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s16).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s16 SoundnessSapicNestedDestructors.siblings_succeed.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s16))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s16 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SoundnessSapicNestedDestructors.siblings_succeed := (semantics_iff SoundnessSapicNestedDestructors.siblings_succeed.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s16, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s16) (by native_decide)⟩
end SoundnessSapicNestedDestructors.Replay
