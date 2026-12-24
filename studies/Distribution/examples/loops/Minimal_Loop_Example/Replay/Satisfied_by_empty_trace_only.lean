-- The replay of Tamarin's trace for lemma `Satisfied_by_empty_trace_only` of `examples/loops/Minimal_Loop_Example.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.loops.Minimal_Loop_Example.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.loops.Minimal_Loop_Example.ReplayModel

set_option tamarin.corpusLemmas true

namespace Minimal_Loop_Example.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty

theorem r0 : s0.Reachable transition := .base

theorem reachable : s0.Reachable transition := r0

theorem linear : Linear TamarinDyLean.DFact s0 := linear_of_nodup s0 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s0).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s0 Minimal_Loop_Example.Satisfied_by_empty_trace_only.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s0))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s0 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Minimal_Loop_Example.Satisfied_by_empty_trace_only := (semantics_iff Minimal_Loop_Example.Satisfied_by_empty_trace_only.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s0, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s0) (by native_decide)⟩
end Minimal_Loop_Example.Replay
