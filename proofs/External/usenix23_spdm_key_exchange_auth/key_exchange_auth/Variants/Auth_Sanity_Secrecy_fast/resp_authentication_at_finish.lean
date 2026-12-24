import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishAgreement

namespace spdm_kex.resp_authentication_at_finish
open Tamarin.Semantics GroundExecution Certificates SignedRecord StatePhases FinishAgreement
open RootProtection (T E cls)
open PeerCredentials (row)
open ResponseSignatures (freshBuilt)
set_option maxRecDepth 8192

theorem proof : spdm_kex.resp_authentication_at_finish := by
  rintro tr adm θ _ sid _ tid _ pk1 _ pk _ secret _ owner _ ltk _ transcript _ role _ t u ⟨commit,honest⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "Commit" [cls sid,cls tid,cls pk1,cls pk,cls secret,cls transcript,cls role]) commit
  change ex.trace.actionOccursAt (row "Honest" [cls owner,cls ltk,cls pk]) t at honest
  change ep ∈ [(R[20],R[20].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  have used : cls (v σ "somepkR") = cls pk := Option.some.inj (col same 3)
  obtain ⟨τ,k,lt,sent,peer,ss,bag⟩ := finish20 valid adm fire honest used
  have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (col same 4))
  have recEq := bag.trans (show cls (R[20].actions[6].args[5].inst σ) = cls transcript from Option.some.inj (col same 5))
  let prior := sent.firingAt valid
  have act := prior.action R[19].actions[6] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [cls (fresh τ "sid"),cls (fresh τ "tidR"),pkOf τ "ltkR",
    cls (v τ "handshake_secret"),cls (R[19].actions[6].args[4].inst τ),cls (.pub "Resp".toUTF8)]) _ at act
  rw [peer,secretEq,recEq] at act
  refine ⟨fresh τ "sid",freshBuilt prior _,fresh τ "tidR",freshBuilt prior _,.pub "Resp".toUTF8,(Value.pub "Resp").built,
    ((k+1 : Nat) : Rat),act,?_⟩
  change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
  exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms proof
end spdm_kex.resp_authentication_at_finish
