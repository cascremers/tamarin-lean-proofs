-- The replay of Tamarin's trace for lemma `false_safety` of `examples/regression/trace/partial-evaluation-collision.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.partial_evaluation_collision.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.partial_evaluation_collision.ReplayModel

set_option tamarin.corpusLemmas true

namespace PartialEvaluationCollision.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig PartialEvaluationCollision.Dec___VARIANT_2.deep bs1 (by native_decide) (by native_decide))

theorem reachable : s1.Reachable transition := r1

theorem linear : Linear TamarinDyLean.DFact s1 := linear_of_nodup s1 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s1).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s1 PartialEvaluationCollision.false_safety.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s1))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s1 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ PartialEvaluationCollision.false_safety := fun h => TamarinDyLean.ev_false (actionAt_iff s1) (by native_decide) (((semantics_iff PartialEvaluationCollision.false_safety.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s1 reachable linear restrictions_hold)
end PartialEvaluationCollision.Replay
