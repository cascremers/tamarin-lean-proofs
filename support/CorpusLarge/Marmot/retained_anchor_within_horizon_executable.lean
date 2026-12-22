import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.retained_anchor_within_horizon_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Retained_Anchor_Within_Horizon
    namedStep 16 (by decide) { fresh := [("run", 0)] },
    -- Replay_From_Retained_Anchor
    namedStep 43 (by decide) { messages := [("anchor", .pub "e1"),
        ("branch", .pub "late"),
        ("group", .pub "group"),
        ("run", .fresh 0)] },
    -- Derive_Better_By_Digest_Tie
    namedStep 31 (by decide) { messages := [("committer", .pub "c00"),
        ("digest_l", .pub "gff"),
        ("digest_w", .pub "g00"),
        ("effective", .pub "d2"),
        ("loser", .pub "online"),
        ("priority", .pub "p1"),
        ("quorum", .pub "qno"),
        ("raw_l", .pub "d2"),
        ("raw_w", .pub "d2"),
        ("run", .fresh 0),
        ("winner", .pub "late"),
        ("witness", .pub "w1")] },
    -- Select_Right
    namedStep 52 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "online"),
        ("reason", .pub "digest_tie"),
        ("right", .pub "late"),
        ("run", .fresh 0)] },
    -- Apply_Selected_Canonical_Branch
    namedStep 53 (by decide) { messages := [("branch", .pub "late"),
        ("client", .pub "alice"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.retained_anchor_within_horizon_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, 5, 6, ?_, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨5, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.retained_anchor_within_horizon_executable
