import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.three_branch_permutation_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Three_Branch_Permutation
    namedStep 7 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Effective_Depth
    namedStep 26 (by decide) { messages := [("committer_l", .pub "c00"),
        ("committer_w", .pub "c00"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective_l", .pub "d3"),
        ("effective_w", .pub "d4"),
        ("loser", .pub "mid"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("quorum_l", .pub "qno"),
        ("quorum_w", .pub "qno"),
        ("raw_l", .pub "d3"),
        ("raw_w", .pub "d4"),
        ("run", .fresh 0),
        ("winner", .pub "best"),
        ("witness_l", .pub "w9"),
        ("witness_w", .pub "w1")] },
    -- Derive_Better_By_Effective_Depth
    namedStep 26 (by decide) { messages := [("committer_l", .pub "c00"),
        ("committer_w", .pub "c00"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective_l", .pub "d2"),
        ("effective_w", .pub "d4"),
        ("loser", .pub "low"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("quorum_l", .pub "qno"),
        ("quorum_w", .pub "qno"),
        ("raw_l", .pub "d2"),
        ("raw_w", .pub "d4"),
        ("run", .fresh 0),
        ("winner", .pub "best"),
        ("witness_l", .pub "w9"),
        ("witness_w", .pub "w1")] },
    -- Select_Three_First
    namedStep 46 (by decide) { messages := [("client", .pub "alice"),
        ("reason_second", .pub "effective_depth"),
        ("reason_third", .pub "effective_depth"),
        ("run", .fresh 0),
        ("second", .pub "mid"),
        ("third", .pub "low"),
        ("winner", .pub "best")] },
    -- Select_Three_Third
    namedStep 48 (by decide) { messages := [("client", .pub "bob"),
        ("first", .pub "low"),
        ("reason_first", .pub "effective_depth"),
        ("reason_second", .pub "effective_depth"),
        ("run", .fresh 0),
        ("second", .pub "mid"),
        ("winner", .pub "best")] },
    -- Select_Three_Second
    namedStep 47 (by decide) { messages := [("client", .pub "carol"),
        ("first", .pub "mid"),
        ("reason_first", .pub "effective_depth"),
        ("reason_third", .pub "effective_depth"),
        ("run", .fresh 0),
        ("third", .pub "low"),
        ("winner", .pub "best")] } ]

theorem proof : distributed_convergence_v0.three_branch_permutation_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 5, 6, 7, ?_, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨5, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨7, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.three_branch_permutation_executable
