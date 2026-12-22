import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.stale_rewind_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Stale_Rewind
    namedStep 4 (by decide) { fresh := [("run", 0)] },
    -- Derive_Stale_Beyond_Rewind
    namedStep 24 (by decide) { messages := [("anchor", .pub "e5"),
        ("branch", .pub "late"),
        ("distance", .pub "d7"),
        ("fork_epoch", .pub "e0"),
        ("limit", .pub "d5"),
        ("run", .fresh 0)] },
    -- Select_Left_When_Right_Ineligible
    namedStep 49 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "online"),
        ("right", .pub "late"),
        ("run", .fresh 0)] },
    -- Apply_Selected_Canonical_Branch
    namedStep 53 (by decide) { messages := [("branch", .pub "online"),
        ("client", .pub "alice"),
        ("run", .fresh 0)] },
    -- Derive_Stale_Beyond_Rewind
    namedStep 24 (by decide) { messages := [("anchor", .pub "e5"),
        ("branch", .pub "late"),
        ("distance", .pub "d7"),
        ("fork_epoch", .pub "e0"),
        ("limit", .pub "d5"),
        ("run", .fresh 0)] },
    -- Drop_Permanently_Ineligible_Branch_Proposal
    namedStep 57 (by decide) { messages := [("client", .pub "alice"),
        ("proposal", .pub "stale_proposal"),
        ("run", .fresh 0),
        ("selected", .pub "online"),
        ("stale", .pub "late")] } ]

theorem proof : distributed_convergence_v0.stale_rewind_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, 7, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨7, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.stale_rewind_executable
