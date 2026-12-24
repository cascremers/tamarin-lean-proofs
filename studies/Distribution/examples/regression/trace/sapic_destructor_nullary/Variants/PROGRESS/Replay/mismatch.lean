-- The replay of Tamarin's trace for lemma `mismatch` of `examples/regression/trace/sapic-destructor-nullary+PROGRESS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.sapic_destructor_nullary.Variants.PROGRESS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.sapic_destructor_nullary.Variants.PROGRESS.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "PROGRESS"
set_option tamarin.namespaceSuffix "_PROGRESS"

namespace SapicDestructorNullary_PROGRESS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [4])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"destructor.9", .msg⟩, .app "ok" [])]
def i5 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i6 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [2])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.1", .msg⟩, .app "ok" [])]
def i8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.1", .msg⟩, .app "ok" [])]
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [20])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"destructor.7", .msg⟩, .app "ok" [])]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [22])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"destructor.7", .msg⟩, .app "ok" []), (⟨"y.2", .msg⟩, .app "c" [.app "ok" []])]
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [24])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.2", .msg⟩, .app "c" [.app "ok" []])]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [26])⟩
def s14 : ExecTrace := runStep transition s13 i14

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.eventMissing_0_12.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letad_0_2.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letad_1_2.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letad_4_2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.eventMismatch_0_22.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letyd_1_111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letyd_3_111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.eventSeeny_0_1111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letycd_0_112.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letycd_1_112.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letycd_3_112.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.letycd_5_112.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SapicDestructorNullary_PROGRESS.eventNestedy_0_1121.deep bs14 (by native_decide) (by native_decide))

theorem reachable : s14.Reachable transition := r14

theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s14).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s14 SapicDestructorNullary_PROGRESS.mismatch.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s14))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SapicDestructorNullary_PROGRESS.mismatch := (semantics_iff SapicDestructorNullary_PROGRESS.mismatch.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s14, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s14) (by native_decide)⟩
end SapicDestructorNullary_PROGRESS.Replay
