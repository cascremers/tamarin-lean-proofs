import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.delivery_order_robustness_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Delivery_Order_Robustness
    namedStep 23 (by decide) { fresh := [("run", 0)] },
    -- Observe_Delivered_Input
    namedStep 35 (by decide) { messages := [("input", .pub "selected_app"),
        ("run", .fresh 0)] },
    -- Accept_Pending_Delivery_Input
    namedStep 37 (by decide) { messages := [("input", .pub "selected_app"),
        ("run", .fresh 0)] },
    -- Ignore_Duplicate_Delivery
    namedStep 38 (by decide) { messages := [("input", .pub "selected_app"),
        ("run", .fresh 0)] },
    -- Release_Delayed_Input
    namedStep 36 (by decide) { messages := [("input", .pub "losing_app"),
        ("run", .fresh 0)] },
    -- Derive_Better_By_Effective_Depth
    namedStep 26 (by decide) { messages := [("committer_l", .pub "c00"),
        ("committer_w", .pub "c00"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective_l", .pub "d1"),
        ("effective_w", .pub "d2"),
        ("loser", .pub "losing"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("quorum_l", .pub "qno"),
        ("quorum_w", .pub "qno"),
        ("raw_l", .pub "d1"),
        ("raw_w", .pub "d2"),
        ("run", .fresh 0),
        ("winner", .pub "selected"),
        ("witness_l", .pub "w1"),
        ("witness_w", .pub "w1")] },
    -- Accept_Pending_Delivery_Input
    namedStep 37 (by decide) { messages := [("input", .pub "losing_app"),
        ("run", .fresh 0)] },
    -- Observe_Delivered_Input
    namedStep 35 (by decide) { messages := [("input", .pub "selected_commit"),
        ("run", .fresh 0)] },
    -- Accept_Pending_Delivery_Input
    namedStep 37 (by decide) { messages := [("input", .pub "selected_commit"),
        ("run", .fresh 0)] },
    -- Release_Delayed_Input
    namedStep 36 (by decide) { messages := [("input", .pub "losing_commit"),
        ("run", .fresh 0)] },
    -- Accept_Pending_Delivery_Input
    namedStep 37 (by decide) { messages := [("input", .pub "losing_commit"),
        ("run", .fresh 0)] },
    -- Release_Delivery_View_After_Pending_Inputs
    namedStep 39 (by decide) { messages := [("client", .pub "carol"),
        ("left", .pub "selected"),
        ("right", .pub "losing"),
        ("run", .fresh 0)] },
    -- Select_Left
    namedStep 51 (by decide) { messages := [("client", .pub "carol"),
        ("left", .pub "selected"),
        ("reason", .pub "effective_depth"),
        ("right", .pub "losing"),
        ("run", .fresh 0)] },
    -- Apply_Selected_Canonical_Branch
    namedStep 53 (by decide) { messages := [("branch", .pub "selected"),
        ("client", .pub "carol"),
        ("run", .fresh 0)] },
    -- Emit_Accepted_App_Output
    namedStep 54 (by decide) { messages := [("app", .pub "app_selected"),
        ("branch", .pub "selected"),
        ("client", .pub "carol"),
        ("run", .fresh 0)] },
    -- Release_Delivery_View_After_Pending_Inputs
    namedStep 39 (by decide) { messages := [("client", .pub "frank"),
        ("left", .pub "losing"),
        ("right", .pub "selected"),
        ("run", .fresh 0)] },
    -- Select_Right
    namedStep 52 (by decide) { messages := [("client", .pub "frank"),
        ("left", .pub "losing"),
        ("reason", .pub "effective_depth"),
        ("right", .pub "selected"),
        ("run", .fresh 0)] },
    -- Apply_Selected_Canonical_Branch
    namedStep 53 (by decide) { messages := [("branch", .pub "selected"),
        ("client", .pub "frank"),
        ("run", .fresh 0)] },
    -- Invalidate_Losing_Branch_App
    namedStep 58 (by decide) { messages := [("app", .pub "app_losing"),
        ("client", .pub "carol"),
        ("losing", .pub "losing"),
        ("run", .fresh 0),
        ("selected", .pub "selected")] },
    -- Emit_Invalidated_App_Disposition
    namedStep 59 (by decide) { messages := [("app", .pub "app_losing"),
        ("branch", .pub "losing"),
        ("reason", .pub "losing_branch"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.delivery_order_robustness_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, 4, 5, 6, 14, 18, 15, 19, 16, 21, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨5, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))
  · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨14, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨18, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨15, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨19, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨16, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨21, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.delivery_order_robustness_executable
