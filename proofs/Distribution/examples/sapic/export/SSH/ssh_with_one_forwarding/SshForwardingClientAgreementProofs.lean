import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicBigSshOneFwd
import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingClientAgreement

namespace SSH
open Tamarin.Semantics Forwarding Forwarding.Channel
set_option maxHeartbeats 15000000

theorem injSP_proof : injSP := by
  apply injSP.semantics_iff.mp
  intro tr adm θ ht a _ b _ skS _ skP _ level _ time accept
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,fire,rfl,same⟩ := Execution.fired_of_action (T := deep) ok accept
  change ep ∈ [(ruleAt 63,act0 63)] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j,lt,ev⟩ := clientAccepted ok fire adm θ ht
  refine ⟨tick j,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt),?_⟩
  have one : (serverSession σ).a = Q a := congrArg (field 0) same
  have two : (serverSession σ).b = Q b := congrArg (field 1) same
  have three : (serverSession σ).server = Q skS := congrArg (field 2) same
  have four : (serverSession σ).client = Q skP := congrArg (field 3) same
  have five : (serverSession σ).level = Q level := congrArg (field 4) same
  change ex.trace.actionOccursAt (row "AcceptP2" [Q a,Q b,Q skS,Q skP,Q level]) (tick j)
  rw [← one,← two,← three,← four,← five]
  exact ev

end SSH
