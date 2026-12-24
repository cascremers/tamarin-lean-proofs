-- The replay of Tamarin's trace for lemma `proposal_canonical_consumption_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.marmot.distributed_convergence_v0`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.marmot.distributed_convergence_v0

set_option tamarin.corpusLemmas true

namespace distributed_convergence_v0.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"run", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"committer_l", .msg⟩, .pub "c00"), (⟨"committer_w", .msg⟩, .pub "c00"), (⟨"digest_l", .msg⟩, .pub "g00"), (⟨"digest_w", .msg⟩, .pub "gff"), (⟨"effective_l", .msg⟩, .pub "d1"), (⟨"effective_w", .msg⟩, .pub "d2"), (⟨"loser", .msg⟩, .pub "losing"), (⟨"priority_l", .msg⟩, .pub "p1"), (⟨"priority_w", .msg⟩, .pub "p1"), (⟨"quorum_l", .msg⟩, .pub "qno"), (⟨"quorum_w", .msg⟩, .pub "qno"), (⟨"raw_l", .msg⟩, .pub "d1"), (⟨"raw_w", .msg⟩, .pub "d2"), (⟨"run", .msg⟩, .fresh 0), (⟨"winner", .msg⟩, .pub "selected"), (⟨"witness_l", .msg⟩, .pub "w1"), (⟨"witness_w", .msg⟩, .pub "w1")]
def i2 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2, 9, 10, 11])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "alice"), (⟨"left", .msg⟩, .pub "selected"), (⟨"reason", .msg⟩, .pub "effective_depth"), (⟨"right", .msg⟩, .pub "losing"), (⟨"run", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4, 17, 6, 7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "selected"), (⟨"client", .msg⟩, .pub "alice"), (⟨"run", .msg⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [19, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "selected"), (⟨"client", .msg⟩, .pub "alice"), (⟨"proposal", .msg⟩, .pub "remove_bob"), (⟨"proposal_branch", .msg⟩, .pub "proposal_pending"), (⟨"run", .msg⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [21, 12, 14])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "alice"), (⟨"losing", .msg⟩, .pub "losing"), (⟨"proposal", .msg⟩, .pub "losing_remove"), (⟨"run", .msg⟩, .fresh 0), (⟨"selected", .msg⟩, .pub "selected")]
def i6 : transition.Input := ⟨.rule ⟨56, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [21, 13, 15, 8])⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Init_Proposal_Canonical_Consumption.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Derive_Better_By_Effective_Depth.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Select_Left.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Apply_Selected_Canonical_Branch.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Proposal_Consumed_By_Canonical_Branch.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Defer_Eligible_Losing_Branch_Proposal.deep bs6 (by native_decide) (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 distributed_convergence_v0.proposal_canonical_consumption_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : distributed_convergence_v0.proposal_canonical_consumption_executable := (semantics_iff distributed_convergence_v0.proposal_canonical_consumption_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s6, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s6) (by native_decide)⟩
end distributed_convergence_v0.Replay
