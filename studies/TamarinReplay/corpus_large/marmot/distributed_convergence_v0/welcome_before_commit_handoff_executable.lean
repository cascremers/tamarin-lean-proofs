-- The replay of Tamarin's trace for lemma `welcome_before_commit_handoff_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.marmot.distributed_convergence_v0`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.marmot.distributed_convergence_v0

set_option tamarin.corpusLemmas true

namespace distributed_convergence_v0.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"run", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1"), (⟨"welcome", .msg⟩, .pub "carol_welcome")]
def i2 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1"), (⟨"welcome", .msg⟩, .pub "carol_welcome")]
def i3 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1"), (⟨"welcome", .msg⟩, .pub "carol_welcome")]
def i4 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [3])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1")]
def i5 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [4, 11, 13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1"), (⟨"welcome", .msg⟩, .pub "carol_welcome")]
def i6 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [3])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1"), (⟨"welcome", .msg⟩, .pub "carol_welcome")]
def i7 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [3])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "invite_branch"), (⟨"client", .msg⟩, .pub "carol"), (⟨"commit", .msg⟩, .pub "invite_commit"), (⟨"group", .msg⟩, .pub "group"), (⟨"post_epoch", .msg⟩, .pub "e2"), (⟨"run", .msg⟩, .fresh 0), (⟨"source_epoch", .msg⟩, .pub "e1")]
def i8 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [4, 18, 20])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Init_Welcome_Before_Commit_Handoff.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Welcome_For_Post_Commit_Epoch.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Welcome_For_Post_Commit_Epoch.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Welcome_For_Post_Commit_Epoch.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Classify_Matching_Commit_After_Welcome.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Welcome_For_Post_Commit_Epoch.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Welcome_For_Post_Commit_Epoch.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Classify_Matching_Commit_After_Welcome.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 distributed_convergence_v0.welcome_before_commit_handoff_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : distributed_convergence_v0.welcome_before_commit_handoff_executable := (semantics_iff distributed_convergence_v0.welcome_before_commit_handoff_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end distributed_convergence_v0.Replay
