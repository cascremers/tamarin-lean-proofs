-- The replay of Tamarin's trace for lemma `lplus_lminus_all` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.ReplayModel

set_option tamarin.corpusLemmas true

namespace WithoutInEventRestriction.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty

theorem r0 : s0.Reachable transition := .base

theorem reachable : s0.Reachable transition := r0

theorem linear : Linear TamarinDyLean.DFact s0 := linear_of_nodup s0 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s0).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s0 WithoutInEventRestriction.lplus_lminus_all.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s0))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s0 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ WithoutInEventRestriction.lplus_lminus_all := fun h => TamarinDyLean.ev_false (actionAt_iff s0) (by native_decide) (((semantics_iff WithoutInEventRestriction.lplus_lminus_all.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s0 reachable linear restrictions_hold)
end WithoutInEventRestriction.Replay
