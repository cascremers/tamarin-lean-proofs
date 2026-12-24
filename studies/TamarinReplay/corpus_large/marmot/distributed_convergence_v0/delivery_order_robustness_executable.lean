-- The replay of Tamarin's trace for lemma `delivery_order_robustness_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.marmot.distributed_convergence_v0`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.marmot.distributed_convergence_v0

set_option tamarin.corpusLemmas true

namespace distributed_convergence_v0.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"run", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "selected_app"), (⟨"run", .msg⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "selected_app"), (⟨"run", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [28])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "selected_app"), (⟨"run", .msg⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6, 30])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "losing_app"), (⟨"run", .msg⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [5])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"committer_l", .msg⟩, .pub "c00"), (⟨"committer_w", .msg⟩, .pub "c00"), (⟨"digest_l", .msg⟩, .pub "g00"), (⟨"digest_w", .msg⟩, .pub "gff"), (⟨"effective_l", .msg⟩, .pub "d1"), (⟨"effective_w", .msg⟩, .pub "d2"), (⟨"loser", .msg⟩, .pub "losing"), (⟨"priority_l", .msg⟩, .pub "p1"), (⟨"priority_w", .msg⟩, .pub "p1"), (⟨"quorum_l", .msg⟩, .pub "qno"), (⟨"quorum_w", .msg⟩, .pub "qno"), (⟨"raw_l", .msg⟩, .pub "d1"), (⟨"raw_w", .msg⟩, .pub "d2"), (⟨"run", .msg⟩, .fresh 0), (⟨"winner", .msg⟩, .pub "selected"), (⟨"witness_l", .msg⟩, .pub "w1"), (⟨"witness_w", .msg⟩, .pub "w1")]
def i6 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [7, 14, 15, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "losing_app"), (⟨"run", .msg⟩, .fresh 0)]
def i7 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [33])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "selected_commit"), (⟨"run", .msg⟩, .fresh 0)]
def i8 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [2])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "selected_commit"), (⟨"run", .msg⟩, .fresh 0)]
def i9 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [39])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "losing_commit"), (⟨"run", .msg⟩, .fresh 0)]
def i10 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [4])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"input", .msg⟩, .pub "losing_commit"), (⟨"run", .msg⟩, .fresh 0)]
def i11 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [43])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "carol"), (⟨"left", .msg⟩, .pub "selected"), (⟨"right", .msg⟩, .pub "losing"), (⟨"run", .msg⟩, .fresh 0)]
def i12 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [9, 41, 30, 45, 37])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "carol"), (⟨"left", .msg⟩, .pub "selected"), (⟨"reason", .msg⟩, .pub "effective_depth"), (⟨"right", .msg⟩, .pub "losing"), (⟨"run", .msg⟩, .fresh 0)]
def i13 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [47, 35, 11, 12])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "selected"), (⟨"client", .msg⟩, .pub "carol"), (⟨"run", .msg⟩, .fresh 0)]
def i14 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [49, 11])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"app", .msg⟩, .pub "app_selected"), (⟨"branch", .msg⟩, .pub "selected"), (⟨"client", .msg⟩, .pub "carol"), (⟨"run", .msg⟩, .fresh 0)]
def i15 : transition.Input := ⟨.rule ⟨54, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [21, 51, 17])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "frank"), (⟨"left", .msg⟩, .pub "losing"), (⟨"right", .msg⟩, .pub "selected"), (⟨"run", .msg⟩, .fresh 0)]
def i16 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [10, 41, 30, 45, 37])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"client", .msg⟩, .pub "frank"), (⟨"left", .msg⟩, .pub "losing"), (⟨"reason", .msg⟩, .pub "effective_depth"), (⟨"right", .msg⟩, .pub "selected"), (⟨"run", .msg⟩, .fresh 0)]
def i17 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [54, 35, 11, 12])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"branch", .msg⟩, .pub "selected"), (⟨"client", .msg⟩, .pub "frank"), (⟨"run", .msg⟩, .fresh 0)]
def i18 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [56, 11])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"app", .msg⟩, .pub "app_losing"), (⟨"client", .msg⟩, .pub "carol"), (⟨"losing", .msg⟩, .pub "losing"), (⟨"run", .msg⟩, .fresh 0), (⟨"selected", .msg⟩, .pub "selected")]
def i19 : transition.Input := ⟨.rule ⟨58, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [26, 51, 18, 19])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"app", .msg⟩, .pub "app_losing"), (⟨"branch", .msg⟩, .pub "losing"), (⟨"reason", .msg⟩, .pub "losing_branch"), (⟨"run", .msg⟩, .fresh 0)]
def i20 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [61, 60])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Init_Delivery_Order_Robustness.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Observe_Delivered_Input.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Pending_Delivery_Input.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Ignore_Duplicate_Delivery.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Release_Delayed_Input.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Derive_Better_By_Effective_Depth.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Pending_Delivery_Input.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Observe_Delivered_Input.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Pending_Delivery_Input.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Release_Delayed_Input.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Accept_Pending_Delivery_Input.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Release_Delivery_View_After_Pending_Inputs.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Select_Left.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Apply_Selected_Canonical_Branch.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Emit_Accepted_App_Output.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Release_Delivery_View_After_Pending_Inputs.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Select_Right.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Apply_Selected_Canonical_Branch.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Invalidate_Losing_Branch_App.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig distributed_convergence_v0.Emit_Invalidated_App_Disposition.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 distributed_convergence_v0.delivery_order_robustness_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : distributed_convergence_v0.delivery_order_robustness_executable := (semantics_iff distributed_convergence_v0.delivery_order_robustness_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s20, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s20) (by native_decide)⟩
end distributed_convergence_v0.Replay
