import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.digest_tie_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Digest_Tie
    namedStep 3 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Digest_Tie
    namedStep 31 (by decide) { messages := [("committer", .pub "c00"),
        ("digest_l", .pub "gff"),
        ("digest_w", .pub "g00"),
        ("effective", .pub "d2"),
        ("loser", .pub "higher_digest"),
        ("priority", .pub "p1"),
        ("quorum", .pub "qno"),
        ("raw_l", .pub "d2"),
        ("raw_w", .pub "d2"),
        ("run", .fresh 0),
        ("winner", .pub "lower_digest"),
        ("witness", .pub "w1")] },
    -- Select_Left
    namedStep 51 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "lower_digest"),
        ("reason", .pub "digest_tie"),
        ("right", .pub "higher_digest"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.digest_tie_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.digest_tie_executable
