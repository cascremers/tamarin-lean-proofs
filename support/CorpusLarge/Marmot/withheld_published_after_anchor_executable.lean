import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.withheld_published_after_anchor_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Withheld_Published_After_Anchor
    namedStep 8 (by decide) { fresh := [("run", 0)] },
    -- Derive_Stale_Beyond_Rewind
    namedStep 24 (by decide) { messages := [("anchor", .pub "e5"),
        ("branch", .pub "late"),
        ("distance", .pub "d7"),
        ("fork_epoch", .pub "e0"),
        ("limit", .pub "d5"),
        ("run", .fresh 0)] },
    -- Derive_Late_Withheld_Rejection
    namedStep 25 (by decide) { messages := [("anchor", .pub "e5"),
        ("branch", .pub "late"),
        ("run", .fresh 0)] },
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
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.withheld_published_after_anchor_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, 6, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.withheld_published_after_anchor_executable
