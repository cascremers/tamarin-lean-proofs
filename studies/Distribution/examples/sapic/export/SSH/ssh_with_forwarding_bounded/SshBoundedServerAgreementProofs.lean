import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.Theory
import Distribution.examples.sapic.export.SSH.Shared.SshBoundedServer

namespace SSH
open Tamarin.Semantics Bounded
set_option maxHeartbeats 15000000

theorem injPS_proof : injPS := by
  intro tr adm θ ht a _ b _ skS _ skP _ level _ time accept
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,fire,rfl,same⟩ := Execution.fired_of_action (T := deep) ok accept
  change ep ∈ [(ruleAt 24,act0 24),(ruleAt 104,act0 104)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  all_goals
    first | obtain ⟨w,built,j,lt,ev⟩ := accepted false ok fire adm θ ht
          | obtain ⟨w,built,j,lt,ev⟩ := accepted true ok fire adm θ ht
    refine ⟨w,built,tick j,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt),?_⟩
    change ex.trace.actionOccursAt (row "AcceptS" [Q a,Q b,Q skS,Q w]) (tick j)
    have one := congrArg (field 0) same
    have two := congrArg (field 1) same
    have three := congrArg (field 2) same
    change _ = Q a at one
    change _ = Q b at two
    change _ = Q skS at three
    rw [← one,← two,← three]
    exact ev

end SSH
