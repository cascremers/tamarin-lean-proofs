import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlEntry

namespace Scytl_Voting_System.Safety
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {ex : Exe} (valid : Valid ex)
include valid

-- Every unlock either follows a successful lookup on the other branch,
-- or it follows the insert performed under the same linear lock token.
def paths : List TermProjection :=
  [⟨"State_11111111111111112111111121",false,[.arg 0]⟩,
   ⟨"State_111111111111111121111111211",false,[.arg 0]⟩,
   ⟨"State_1111111111111111211111112111",false,[.arg 0]⟩,
   ⟨"State_1111111111111111211111112112",false,[.arg 0]⟩,
   ⟨"State_11111111111111112111111121111",false,[.arg 0]⟩,
   ⟨"State_111111111111111121111111211111",false,[.arg 0]⟩,
   ⟨"State_1111111111111111211111112111111",false,[.arg 0]⟩,
   ⟨"State_1111111111111111211111112111112",false,[.arg 0]⟩,
   ⟨"State_11111111111111112111111121111111",false,[.arg 0]⟩,
   ⟨"State_111111111111111121111111211111111",false,[.arg 0]⟩]

theorem afterInsert {id b} (x : Entry ex id b) {i r σ}
    (f : IsFire ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (key : StateProvenance.key (KeyExpr.classAlgebra FV PV E) paths (p.inst E σ) =
      some [lock x.a]) : x.update < i := by
  obtain ⟨ep,he,τ,j,lt,g,same⟩ := StateProvenance.originIn (T := deep)
    paths [(R[66],R[66].conclusions[0])] (by decide +kernel) valid f p hp key
  obtain rfl := List.mem_singleton.mp he
  have matchLock : lock τ = lock x.a := (List.cons.inj (Option.some.inj same)).1
  have u := sameInsert valid g x.stored (matchLock.trans (x.first.trans x.second))
  exact u ▸ lt

theorem unlock {id b} (x : Entry ex id b) {t : Rat}
    (seen : ex.trace.actionOccursAt
      ⟨"Unlock_0",false,[Q (.pub "0".toUTF8),lock x.a, table x.a]⟩ t) : time x.update < t := by
  obtain ⟨ep,he,σ,i,f,rfl,event⟩ := Execution.fired_of_action (T := deep) valid seen
  change ep ∈ [(R[64],R[64].actions[0]),(R[76],R[76].actions[0]),
    (R[78],R[78].actions[0]),(R[80],R[80].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨ep,he,τ,j,_,g,eq⟩ := f.origin valid R[64].premises[0] (.head _)
    change ep ∈ [(R[62],R[62].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : lock τ = lock x.a :=
      (show lock τ = lock σ from congrArg (arg 0) eq).trans (congrArg (arg 1) event)
    have jx := LinearStages.unique (T := deep) (oneLookup valid (lock x.m)) g x.empty
      (p := R[62].premises[0]) (q := R[63].premises[0]) (.head _) (.head _) rfl rfl rfl rfl
      (congrArg some (same.trans x.first)) rfl
    have impossible : ("IsIn" : String) = "IsNotSet" :=
      congrArg (fun r : GroundRuleInstance FV PV E => (r.actions.head?.map Fact.name).getD "")
        (sameStep g x.empty jx)
    contradiction
  · have same : lock σ = lock x.a := congrArg (arg 1) event
    have lt := afterInsert valid x f R[76].premises[0] (.head _)
      (by rw [← same]; rfl)
    unfold time
    exact_mod_cast Nat.add_lt_add_right lt 1
  · have same : lock σ = lock x.a := congrArg (arg 1) event
    have lt := afterInsert valid x f R[78].premises[0] (.head _)
      (by rw [← same]; rfl)
    unfold time
    exact_mod_cast Nat.add_lt_add_right lt 1
  · have same : lock σ = lock x.a := congrArg (arg 1) event
    have lt := afterInsert valid x f R[80].premises[0] (.head _)
      (by rw [← same]; rfl)
    unfold time
    exact_mod_cast Nat.add_lt_add_right lt 1

end Scytl_Voting_System.Safety
