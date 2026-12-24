import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.missing_retained_anchor_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Missing_Retained_Anchor
    namedStep 17 (by decide) { fresh := [("run", 0)] },
    -- Report_Missing_Retained_Anchor
    namedStep 44 (by decide) { messages := [("anchor", .pub "e1"),
        ("branch", .pub "late"),
        ("group", .pub "group"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.missing_retained_anchor_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, 3, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))

#tamarin_check_axioms proof

end distributed_convergence_v0.missing_retained_anchor_executable
