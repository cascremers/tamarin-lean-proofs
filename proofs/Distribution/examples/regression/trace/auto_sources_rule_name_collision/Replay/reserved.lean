-- The replay of Tamarin's trace for lemma `reserved` of `examples/regression/trace/auto-sources-rule-name-collision.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.auto_sources_rule_name_collision.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.auto_sources_rule_name_collision.ReplayModel

set_option tamarin.corpusLemmas true

namespace AutoSourcesRuleNameCollision.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig AutoSourcesRuleNameCollision.Consume___VARIANT_3___AUTO_1.deep bs1 (by native_decide) (by native_decide))

theorem reachable : s1.Reachable transition := r1

theorem linear : Linear TamarinDyLean.DFact s1 := linear_of_nodup s1 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s1).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s1 AutoSourcesRuleNameCollision.reserved.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s1))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s1 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : AutoSourcesRuleNameCollision.reserved := (semantics_iff AutoSourcesRuleNameCollision.reserved.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s1, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s1) (by native_decide)⟩
end AutoSourcesRuleNameCollision.Replay
