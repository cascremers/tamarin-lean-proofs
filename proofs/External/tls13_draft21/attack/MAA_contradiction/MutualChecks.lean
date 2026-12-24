import External.tls13_draft21.attack.MAA_contradiction.MutualSession

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.MutualChecks
open Tamarin.Semantics Marks Credentials Ordinary Itinerary Observations MutualSession

theorem checks : Checks plan := by
  constructor
  · intro t x y h
    simp only [rowsEq,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      List.cons.injEq,and_true] at h
    rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    all_goals first | rfl | exact SampleEquations.verify v50.val (.fresh 0) | exact SampleEquations.verify v79.val (.fresh 1)
  · intro t x y h
    simp only [rowsNeq,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      List.cons.injEq,and_true] at h
    rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact different (by decide)
    · exact different (by decide)
    · exact SampleEquations.one 3
    · exact SampleEquations.two 3 6
    · exact SampleEquations.one 6
    · exact SampleEquations.two 6 3
  · intro i j a x y h k
    simp only [rowsGenLtk,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      List.cons.injEq,and_true] at h k
    rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> rcases k with ⟨rfl,eq,_⟩ | ⟨rfl,eq,_⟩
    · rfl
    · exact False.elim (different (by decide) eq)
    · exact False.elim (different (by decide) eq)
    · rfl
  · intro i j a u v c d h k
    simp only [rowsStart,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      List.cons.injEq,and_true] at h k
    rcases h with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> rcases k with ⟨_,_,eq,rfl⟩ | ⟨_,_,eq,rfl⟩
    · rfl
    · exact False.elim (different (by decide) eq)
    · exact False.elim (different (by decide) eq)
    · rfl

theorem admissible : Mutual_Authentication_Agreement.deep.IsAdmissibleTrace (Itinerary.trace plan) :=
  ⟨MutualSession.isTrace,admits checks⟩

/-- Only one identity commitment by the server occurs during this run. -/
theorem server {id x t} (seen : (Itinerary.trace plan).actionOccursAt
    (row "CIdentity" [id,lit "bob",lit "server",x]) t) :
    t = tick 31 ∧ x = cls v107.val := by
  have h := atRow.mp seen
  simp only [rowsCIdentity,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
    List.cons.injEq,and_true] at h
  rcases h with ⟨_,_,eq,_⟩ | ⟨rfl,_,_,_,rfl⟩
  · exact False.elim (different (by decide) eq)
  · exact ⟨rfl,rfl⟩

#tamarin_check_axioms admissible
#tamarin_check_axioms server
end TLS13Draft21.MutualChecks
