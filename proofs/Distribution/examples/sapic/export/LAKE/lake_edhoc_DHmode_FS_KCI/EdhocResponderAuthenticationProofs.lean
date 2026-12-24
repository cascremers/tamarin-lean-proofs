import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.Theory
import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationCiphertext

namespace edhoc
open Tamarin.Semantics Authentication
set_option maxHeartbeats 15000000

theorem honnestauthRI_proof : honnestauthRI := by
  intro tr adm θ ht p _ r _ k4 _ time l events
  obtain ⟨accepted,registered⟩ := events
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,fire,rfl,same⟩ := Execution.fired_of_action (T := deep) ok accepted
  obtain ⟨sk,key,issued⟩ := honest false ok registered
  by_cases disclosed : Compromised ex i (Q p)
  · obtain ⟨j,lt,ev⟩ := disclosed
    exact Or.inr ⟨tick j,ev,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩
  change ep ∈ [(ruleAt 70,act0 70),(ruleAt 84,act0 84)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  · have pub : ground 70 0 σ = Q p := congrArg (field 0) same
    obtain ⟨j,τ,_,mac,step⟩ := previous 68 70 ok fire (.head _) rfl
    have carry : ground 70 0 τ = ground 70 0 σ := carriesTerm step _ (by decide +kernel)
    exact (macNotSigningKey false ok mac adm θ ht ((carry.trans pub).trans key.symm)).elim
  · have pub : ground 84 0 σ = Q p := congrArg (field 0) same
    have server : ground 84 1 σ = Q r := congrArg (field 1) same
    have sessionKey : ground 84 2 σ = Q k4 := congrArg (field 2) same
    obtain ⟨u,ρ,prior,verifier,step⟩ := previous 82 84 ok fire (.head _) rfl
    have carryPub : ground 84 0 ρ = ground 84 0 σ := carriesTerm step _ (by decide +kernel)
    have carryServer : ground 84 1 ρ = ground 84 1 σ := carriesTerm step _ (by decide +kernel)
    have carryKey : ground 84 2 ρ = ground 84 2 σ := carriesTerm step _ (by decide +kernel)
    obtain ⟨j,τ,before,signer,data,publicKey⟩ := signedBefore false ok verifier adm θ ht issued
      ((carryPub.trans pub).trans key.symm) (Nat.le_of_lt prior) (key ▸ disclosed)
    obtain ⟨h,lt,k3,built,ev⟩ := initiator ok signer
    have signerKey : ground 34 0 τ = Q p := publicKey.trans key
    have peer : ground 34 1 τ = Q r := ((hashRecipient ok signer data).trans carryServer).trans server
    have dh : ground 34 3 τ = Q k4 := ((signedSessionKey (resp := false) data).trans carryKey).trans sessionKey
    rw [signerKey,peer,dh] at ev
    exact Or.inl ⟨tick h,k3,built,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ (by omega)),ev⟩

end edhoc
