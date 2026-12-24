-- The replay of Tamarin's trace for lemma `false_induction` of `examples/regression/trace/soundness-induction-empty-equality.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_induction_empty_equality.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_induction_empty_equality.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessInductionEmptyEquality.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty

theorem r0 : s0.Reachable transition := .base

theorem reachable : s0.Reachable transition := r0

theorem linear : Linear TamarinDyLean.DFact s0 := linear_of_nodup s0 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s0).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s0 SoundnessInductionEmptyEquality.false_induction.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s0))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s0 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ SoundnessInductionEmptyEquality.false_induction := fun h => TamarinDyLean.ev_false (actionAt_iff s0) (by native_decide) (((semantics_iff SoundnessInductionEmptyEquality.false_induction.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s0 reachable linear restrictions_hold)
end SoundnessInductionEmptyEquality.Replay
