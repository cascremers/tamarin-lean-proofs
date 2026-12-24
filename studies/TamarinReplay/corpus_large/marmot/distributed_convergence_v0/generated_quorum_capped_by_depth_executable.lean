-- The replay of Tamarin's trace for lemma `generated_quorum_capped_by_depth_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.marmot.distributed_convergence_v0`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.marmot.distributed_convergence_v0

set_option tamarin.corpusLemmas true

namespace distributed_convergence_v0.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"run", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"committer_l", .msg⟩, .pub "c6f6e6c696e65"), (⟨"committer_w", .msg⟩, .pub "c7769746868656c64"), (⟨"digest_l", .msg⟩, .pub "gff"), (⟨"digest_w", .msg⟩, .pub "g00"), (⟨"effective_l", .msg⟩, .pub "d5"), (⟨"effective_w", .msg⟩, .pub "d6"), (⟨"loser", .msg⟩, .pub "online"), (⟨"priority_l", .msg⟩, .pub "p1"), (⟨"priority_w", .msg⟩, .pub "p1"), (⟨"quorum_l", .msg⟩, .pub "qyes"), (⟨"quorum_w", .msg⟩, .pub "qno"), (⟨"raw_l", .msg⟩, .pub "d3"), (⟨"raw_w", .msg⟩, .pub "d6"), (⟨"run", .msg⟩, .fresh 0), (⟨"winner", .msg⟩, .pub "withheld"), (⟨"witness_l", .msg⟩, .pub "w6"), (⟨"witness_w", .msg⟩, .pub "w0")]
def i2 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2, 10, 9, 11])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "alice"), (⟨"left", .msg⟩, .pub "withheld"), (⟨"reason", .msg⟩, .pub "effective_depth"), (⟨"right", .msg⟩, .pub "online"), (⟨"run", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4, 13, 6, 8])⟩
def s3 : ExecTrace := runStep transition s2 i3

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Init_Generated_Family_QuorumCappedByDepth.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Derive_Better_By_Effective_Depth.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Select_Left.deep bs3 (by native_decide) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s3).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s3 distributed_convergence_v0.generated_quorum_capped_by_depth_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s3))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : distributed_convergence_v0.generated_quorum_capped_by_depth_executable := (semantics_iff distributed_convergence_v0.generated_quorum_capped_by_depth_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s3, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s3) (by native_decide)⟩
end distributed_convergence_v0.Replay
