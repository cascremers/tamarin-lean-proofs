-- The replay of Tamarin's trace for lemma `beyond_anchor_invalidated_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.marmot.distributed_convergence_v0`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.marmot.distributed_convergence_v0

set_option tamarin.corpusLemmas true

namespace distributed_convergence_v0.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"run", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"anchor", .msg⟩, .pub "e2"), (⟨"branch", .msg⟩, .pub "stale"), (⟨"group", .msg⟩, .pub "group"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1")]
def i2 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2, 3, 7, 8])⟩
def s2 : ExecTrace := runStep transition s1 i2

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Init_Beyond_Anchor_Invalidation.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Invalidate_Commit_Beyond_Anchor.deep bs2 (by native_decide) (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear TamarinDyLean.DFact s2 := linear_of_nodup s2 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s2).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s2 distributed_convergence_v0.beyond_anchor_invalidated_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s2))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : distributed_convergence_v0.beyond_anchor_invalidated_executable := (semantics_iff distributed_convergence_v0.beyond_anchor_invalidated_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s2, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s2) (by native_decide)⟩
end distributed_convergence_v0.Replay
