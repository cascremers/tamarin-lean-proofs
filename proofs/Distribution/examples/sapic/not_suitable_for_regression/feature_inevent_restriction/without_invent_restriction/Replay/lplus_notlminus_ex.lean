-- The replay of Tamarin's trace for lemma `lplus_notlminus_ex` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.ReplayModel

set_option tamarin.corpusLemmas true

namespace WithoutInEventRestriction.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?x") _ (by native_decide))

theorem reachable : s1.Reachable transition := r1

theorem linear : Linear TamarinDyLean.DFact s1 := linear_of_nodup s1 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s1).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s1 WithoutInEventRestriction.lplus_notlminus_ex.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s1))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s1 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : WithoutInEventRestriction.lplus_notlminus_ex := (semantics_iff WithoutInEventRestriction.lplus_notlminus_ex.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s1, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s1) (by native_decide)⟩
end WithoutInEventRestriction.Replay
