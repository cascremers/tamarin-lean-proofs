import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.generated_committer_tie_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Generated_Family_CommitterTie
    namedStep 14 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Committer_Tie
    namedStep 30 (by decide) { messages := [("committer_l", .pub "c7a"),
        ("committer_w", .pub "c61"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective", .pub "d2"),
        ("loser", .pub "higher_committer"),
        ("priority", .pub "p1"),
        ("quorum", .pub "qno"),
        ("raw_l", .pub "d2"),
        ("raw_w", .pub "d2"),
        ("run", .fresh 0),
        ("winner", .pub "lower_committer"),
        ("witness", .pub "w1")] },
    -- Select_Left
    namedStep 51 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "lower_committer"),
        ("reason", .pub "committer_tie"),
        ("right", .pub "higher_committer"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.generated_committer_tie_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.generated_committer_tie_executable
