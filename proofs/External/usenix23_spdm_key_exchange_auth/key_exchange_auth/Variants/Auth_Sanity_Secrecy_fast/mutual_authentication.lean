import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishAgreement

namespace spdm_kex.mutual_authentication
open Tamarin.Semantics GroundExecution Certificates SignedRecord StatePhases FinishAgreement
open RootProtection (T E cls)
open PeerCredentials (row)
open ResponseSignatures (freshBuilt)
set_option maxRecDepth 8192

theorem proof : spdm_kex.mutual_authentication := by
  rintro tr adm θ _ sid _ tid _ pk1 _ pk _ secret _ owner _ ltk _ transcript _ role _ t u ⟨commit,honest⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "CommitMutAuth" [cls sid,cls tid,cls pk1,cls pk,cls secret,cls transcript,cls role]) commit
  change ex.trace.actionOccursAt (row "Honest" [cls owner,cls ltk,cls pk]) t at honest
  change ep ∈ [(R[28],R[28].actions[9]),(R[29],R[29].actions[5])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have used : cls (v σ "somepkI") = cls pk := Option.some.inj (col same 3)
    obtain ⟨τ,k,lt,sent,peer,partner,ss,bag⟩ := finish28 valid adm fire honest used
    have own : pkOf σ "ltkR" = cls pk1 := Option.some.inj (col same 2)
    have roleEq : cls (.pub "Resp".toUTF8) = cls role := Option.some.inj (col same 6)
    have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (col same 4))
    have recEq := bag.trans (show cls (R[28].actions[9].args[5].inst σ) = cls transcript from Option.some.inj (col same 5))
    let prior := sent.firingAt valid
    have act := prior.action R[27].actions[6] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuth" [cls (fresh τ "sid"),cls (fresh τ "tid"),pkOf τ "ltkI",
      cls (v τ "somepkR"),cls (v τ "handshake_secret"),cls (R[27].actions[6].args[5].inst τ),cls (.pub "Init".toUTF8)]) _ at act
    rw [peer,partner,own,secretEq,recEq] at act
    refine ⟨fresh τ "sid",freshBuilt prior _,fresh τ "tid",freshBuilt prior _,.pub "Init".toUTF8,(Value.pub "Init").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have mismatch : cls (.pub "Resp".toUTF8) = cls (.pub "Init".toUTF8) := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : "Resp" ≠ "Init") (signature.literals _ _ mismatch)
  · have used : cls (v σ "somepkR") = cls pk := Option.some.inj (col same 3)
    obtain ⟨τ,k,lt,sent,peer,partner,ss,bag⟩ := finish29 valid adm fire honest used
    have own : pkOf σ "ltkI" = cls pk1 := Option.some.inj (col same 2)
    have roleEq : cls (.pub "Init".toUTF8) = cls role := Option.some.inj (col same 6)
    have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (col same 4))
    have recEq := bag.trans (show cls (R[29].actions[5].args[5].inst σ) = cls transcript from Option.some.inj (col same 5))
    let prior := sent.firingAt valid
    have act := prior.action R[28].actions[8] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuth" [cls (fresh τ "sid"),cls (fresh τ "tidR"),pkOf τ "ltkR",
      cls (v τ "somepkI"),cls (v τ "handshake_secret"),cls (R[28].actions[8].args[5].inst τ),cls (.pub "Resp".toUTF8)]) _ at act
    rw [peer,partner,own,secretEq,recEq] at act
    refine ⟨fresh τ "sid",freshBuilt prior _,fresh τ "tidR",freshBuilt prior _,.pub "Resp".toUTF8,(Value.pub "Resp").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have mismatch : cls (.pub "Init".toUTF8) = cls (.pub "Resp".toUTF8) := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : "Init" ≠ "Resp") (signature.literals _ _ mismatch)

#tamarin_check_axioms proof
end spdm_kex.mutual_authentication
