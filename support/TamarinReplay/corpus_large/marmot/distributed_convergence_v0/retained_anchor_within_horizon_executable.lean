-- The replay of Tamarin's trace for lemma `retained_anchor_within_horizon_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.marmot.distributed_convergence_v0`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.marmot.distributed_convergence_v0

set_option tamarin.corpusLemmas true

namespace distributed_convergence_v0.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"run", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"anchor", .msg⟩, .pub "e1"), (⟨"branch", .msg⟩, .pub "late"), (⟨"group", .msg⟩, .pub "group"), (⟨"run", .msg⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨43, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [6, 10, 11, 12])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"committer", .msg⟩, .pub "c00"), (⟨"digest_l", .msg⟩, .pub "gff"), (⟨"digest_w", .msg⟩, .pub "g00"), (⟨"effective", .msg⟩, .pub "d2"), (⟨"loser", .msg⟩, .pub "online"), (⟨"priority", .msg⟩, .pub "p1"), (⟨"quorum", .msg⟩, .pub "qno"), (⟨"raw_l", .msg⟩, .pub "d2"), (⟨"raw_w", .msg⟩, .pub "d2"), (⟨"run", .msg⟩, .fresh 0), (⟨"winner", .msg⟩, .pub "late"), (⟨"witness", .msg⟩, .pub "w1")]
def i3 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 16, 15, 17])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "alice"), (⟨"left", .msg⟩, .pub "online"), (⟨"reason", .msg⟩, .pub "digest_tie"), (⟨"right", .msg⟩, .pub "late"), (⟨"run", .msg⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 21, 6, 14])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "late"), (⟨"client", .msg⟩, .pub "alice"), (⟨"run", .msg⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [23, 6])⟩
def s5 : ExecTrace := runStep transition s4 i5

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Init_Retained_Anchor_Within_Horizon.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Replay_From_Retained_Anchor.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Derive_Better_By_Digest_Tie.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Select_Right.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Apply_Selected_Canonical_Branch.deep bs5 (by native_decide) (by native_decide))

theorem reachable : s5.Reachable transition := r5

theorem linear : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s5).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s5 distributed_convergence_v0.retained_anchor_within_horizon_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s5))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s5 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : distributed_convergence_v0.retained_anchor_within_horizon_executable := (semantics_iff distributed_convergence_v0.retained_anchor_within_horizon_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s5, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s5) (by native_decide)⟩
end distributed_convergence_v0.Replay
