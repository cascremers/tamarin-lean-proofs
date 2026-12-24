import External.tls13_draft21.Shared.ModelChecks.StandardSession
import External.tls13_draft21.Shared.ModelChecks.Fields

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.StandardChecks
open Tamarin.Semantics Marks Credentials Ordinary Itinerary Observations StandardSession

theorem checks : Checks plan := by
  constructor
  · intro t x y h
    simp only [rowsEq,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      List.cons.injEq,and_true] at h
    rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    all_goals first | rfl | exact SampleEquations.verify v47.val (.fresh 0)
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

theorem admissible : B.IsAdmissibleTrace (Itinerary.trace plan) :=
  ⟨StandardSession.isTrace,admits checks⟩

private theorem peel {x y u v : M}
    (eq : cls (.app "Expand" [x,u,.pub "32".toUTF8]) = cls (.app "Expand" [y,v,.pub "32".toUTF8])) :
    cls x = cls y ∧ cls u = cls v := by
  rw [Fields.applied,Fields.applied] at eq
  have l := Fields.args (f := "Expand") rfl eq
  exact ⟨(List.cons.inj l).1,(List.cons.inj (List.cons.inj l).2).1⟩

/-- The two key records of this session agree after swapping directions.
Their first components are distinct because the key labels are distinct. -/
theorem directional : cls v85.val ≠ cls v86.val := by
  intro eq
  have swapped := pairParts (a := v83.val) (b := v84.val) (c := v84.val) (d := v83.val) eq
  have ats := (peel (x := v65.val) (y := v67.val) (u := v82.val) (v := v82.val) swapped.1).1
  have labels := (peel (x := v30.val) (y := v30.val) (u := v64.val) (v := v66.val) ats).2
  exact different (a := "clientats") (b := "serverats") (by decide)
    (pairParts (a := .pub "clientats".toUTF8) (b := v63.val)
      (c := .pub "serverats".toUTF8) (d := v63.val) labels).1

#tamarin_check_axioms admissible
#tamarin_check_axioms directional
end TLS13Draft21.StandardChecks
