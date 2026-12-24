import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishChecks
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.CredentialDigests
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ResponderAuth

namespace composition_spdm_fix.FinishAgreement
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret FinishChecks FinishRecords
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev pkOf (σ : GSubst FV PV) (ltk : String) := cls (.app "pk" [fresh σ ltk])

theorem finish42 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[42] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,cls ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[41] τ ∧ pkOf τ "ltkR" = pk ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[41].actions[6].args[4].inst τ) = cls (R[42].actions[6].args[5].inst σ) := by
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive42 valid adm accept honest used
  have session := FinishedKeys.secretsAgree (FinishedKeys.data41 valid sent) (FinishedKeys.data42 valid accept) (Or.inr keys)
  have transcript := match42 valid accept sent whole mac
  have pubEq := (Credential.honestKey valid honest).2.2
  have nonNull : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
    intro eq
    exact TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "pk") (by decide +kernel)
      [ltk] (by decide : T.sig.hasSym "pk" 1 = true) (eq.symm.trans (used.trans (pubEq.trans (Msg.cls_app "pk" [ltk]).symm)))
  have obs := (accept.firingAt valid).action R[42].actions[10] (List.getElem_mem ..)
  have stored := Stored.fromRequester adm (tid := fresh σ "tid") (oid := fresh σ "oidI") (peer := fresh σ "oidR")
    (pk := v σ "somepkR") (digest := v σ "digest") obs nonNull
  have bound := CredentialDigests.installed (ex := ex) adm stored
  have identity := CredentialDigests.certMatches valid sent R[41].premises[1] (List.getElem_mem ..) rfl
    bound (c := v τ "certR") (parts (parts whole).2).1.symm rfl
  exact ⟨τ,k,lt,sent,identity.symm.trans used,session,transcript⟩

theorem resp_authentication_at_finish.proof : composition_spdm_fix.resp_authentication_at_finish := by
  rintro tr adm θ _ sid _ tid _ pk1 _ pk _ secret _ owner _ ltk _ transcript _ role _ t u ⟨commit,honest⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "Commit" [cls sid,cls tid,cls pk1,cls pk,cls secret,cls transcript,cls role]) commit
  change ex.trace.actionOccursAt (row "Honest" [cls owner,cls ltk,cls pk]) t at honest
  change ep ∈ [(R[42],R[42].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  have used : cls (v σ "somepkR") = cls pk := Option.some.inj (FinishedKeys.column same 3)
  obtain ⟨τ,k,lt,sent,peer,ss,bag⟩ := finish42 valid adm fire honest used
  have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (FinishedKeys.column same 4))
  have recEq := bag.trans (show cls (R[42].actions[6].args[5].inst σ) = cls transcript from Option.some.inj (FinishedKeys.column same 5))
  let prior := sent.firingAt valid
  have act := prior.action R[41].actions[6] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [cls (fresh τ "sid"),cls (fresh τ "tidR"),pkOf τ "ltkR",
    cls (v τ "handshake_secret"),cls (R[41].actions[6].args[4].inst τ),cls (.pub "Resp".toUTF8)]) _ at act
  rw [peer,secretEq,recEq] at act
  refine ⟨fresh τ "sid",Credential.freshBuilt sent _,fresh τ "tidR",Credential.freshBuilt sent _,.pub "Resp".toUTF8,(Value.pub "Resp").built,
    ((k+1 : Nat) : Rat),act,?_⟩
  change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
  exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms resp_authentication_at_finish.proof
end composition_spdm_fix.FinishAgreement
