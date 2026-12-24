import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiAlgebra

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} (valid : Valid ex) (adm : Admits ex)
include valid adm

theorem before_next (f : Fire ex i r4 σ) (g : Fire ex j r4 τ) (h : i < j)
    (same : pid σ = pid τ) :
    ∃ n ρ, Fire ex n r18 ρ ∧ n < j ∧ lock ρ = lock σ := by
  obtain ⟨z,_,zj,seen⟩ := unlock_between valid adm f g h same
  obtain ⟨ep,found,θ,k,u,rfl,eq⟩ := Execution.fired_of_action (T := T) valid seen
  change ep ∈ [(r19,r19.actions[0]),(T.rules[39],T.rules[39].actions[0]),
    (T.rules[49],T.rules[49].actions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · obtain ⟨n,ρ,lt,w,fields⟩ := prev valid u r19.premises[0] (.head _) r18 r18.conclusions[0] rfl
    have a : lock ρ = lock θ := Option.some.inj (congrArg (·[0]?) fields)
    have b : lock θ = lock σ := Option.some.inj (congrArg (fun z : F => z.args[0]?) eq)
    exact ⟨n,ρ,w,Nat.lt_trans lt (index_lt zj),a.trans b⟩
  all_goals
    have bad : cls (pair (lit "Yubikey") (v θ "L_pid")) = cls (store σ) :=
      Option.some.inj (congrArg (fun z : F => z.args[1]?) eq)
    exact (other_lock bad).elim

end Yubikey.Counter
