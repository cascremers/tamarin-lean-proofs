import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.Theory
import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationFlow

namespace edhoc
open Tamarin.Semantics Authentication
set_option maxHeartbeats 15000000

theorem honnestauthIR_proof : honnestauthIR := by
  intro tr adm θ ht p _ r _ k3 _ k4 _ time l events
  obtain ⟨accepted,registered⟩ := events
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,fire,rfl,same⟩ := Execution.fired_of_action (T := deep) ok accepted
  obtain ⟨sk,key,issued⟩ := honest true ok registered
  by_cases disclosed : Compromised ex i (Q r)
  · obtain ⟨j,lt,ev⟩ := disclosed
    exact Or.inr ⟨tick j,ev,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩
  change ep ∈ [(ruleAt 34,act0 34),(ruleAt 50,act0 50)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  · have pub : ground 34 1 σ = Q r := congrArg (field 1) same
    have sessionKey : ground 34 2 σ = Q k3 := congrArg (field 2) same
    obtain ⟨u,ρ,prior,verifier,step⟩ := previous 32 34 ok fire (.head _) rfl
    have carryPub : ground 34 1 ρ = ground 34 1 σ := carriesTerm step _ (by decide +kernel)
    have carryKey : ground 34 2 ρ = ground 34 2 σ := carriesTerm step _ (by decide +kernel)
    obtain ⟨j,τ,before,signer,data,publicKey⟩ := signedBefore true ok verifier adm θ ht issued
      ((carryPub.trans pub).trans key.symm) (Nat.le_of_lt prior) (key ▸ disclosed)
    obtain ⟨h,lt,ev⟩ := derived ok signer
    have signerKey : ground 74 0 τ = Q r := publicKey.trans key
    have dh : ground 74 1 τ = Q k3 := ((signedSessionKey (resp := true) data).trans carryKey).trans sessionKey
    rw [signerKey,dh] at ev
    exact Or.inl ⟨tick h,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ (by omega)),ev⟩
  · have pub : ground 50 1 σ = Q r := congrArg (field 1) same
    obtain ⟨j,τ,_,mac,step⟩ := previous 48 50 ok fire (.head _) rfl
    have carry : ground 50 1 τ = ground 50 1 σ := carriesTerm step _ (by decide +kernel)
    exact (macNotSigningKey true ok mac adm θ ht ((carry.trans pub).trans key.symm)).elim

end edhoc
