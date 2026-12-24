-- The replay of Tamarin's trace for lemma `equal_final_arguments_counterexample` of `examples/regression/trace/msr-injective-last.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.msr_injective_last.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.msr_injective_last.ReplayModel

set_option tamarin.corpusLemmas true

namespace InjectiveLast.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"id", .msg⟩, .fresh 0), (⟨"x", .pub⟩, .pub "a")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig InjectiveLast.Create.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig InjectiveLast.Fin.deep bs2 (by native_decide) (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear TamarinDyLean.DFact s2 := linear_of_nodup s2 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s2).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s2 InjectiveLast.equal_final_arguments_counterexample.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s2))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ InjectiveLast.equal_final_arguments_counterexample := fun h => TamarinDyLean.ev_false (actionAt_iff s2) (by native_decide) (((semantics_iff InjectiveLast.equal_final_arguments_counterexample.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s2 reachable linear restrictions_hold)
end InjectiveLast.Replay
