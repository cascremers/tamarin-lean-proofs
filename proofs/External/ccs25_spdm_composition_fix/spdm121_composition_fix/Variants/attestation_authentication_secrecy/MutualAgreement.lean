import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.MutualPK
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.VerifiedPeerKeys
namespace composition_spdm_fix.FinishAgreement
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret FinishChecks FinishRecords
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem finish44 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[44] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,cls ltk,pk]) j) (used : cls (v σ "somepkI") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[43] τ ∧ pkOf τ "ltkI" = pk ∧
      cls (v τ "somepkR") = pkOf σ "ltkR" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[43].actions[6].args[5].inst τ) = cls (R[44].actions[9].args[5].inst σ) := by
  obtain ⟨_,sec,pubEq⟩ := Credential.honestKey valid honest
  have publicEq := used.trans (pubEq.trans (Msg.cls_app "pk" [ltk]).symm)
  have hidden := concealed44 valid adm accept sec publicEq
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive44 valid adm accept hidden
  have session := FinishedKeys.secretsAgree (FinishedKeys.data43 valid sent) (FinishedKeys.data44 valid accept) (Or.inl keys)
  have transcript := match44 valid accept sent whole mac
  have nonNull : cls (v σ "somepkI") ≠ cls (lit "NULL") := by
    intro eq
    exact TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "pk") (by decide +kernel)
      [ltk] (by decide : T.sig.hasSym "pk" 1 = true) (eq.symm.trans publicEq)
  have localStore := CredentialDigests.premiseInstalled valid accept R[44].premises[0] (List.getElem_mem ..)
    (peer := cls (fresh σ "oidI")) (pk := cls (v σ "somepkI")) (digest := cls (v σ "digest_init")) rfl nonNull
  have localBound := CredentialDigests.installed (ex := ex) adm localStore
  have remoteStore := CredentialDigests.premiseInstalled valid sent R[43].premises[0] (List.getElem_mem ..)
    (peer := cls (fresh τ "oidR")) (pk := cls (v τ "somepkR")) (digest := cls (v τ "digest")) rfl (CredentialDigests.nonNull43 valid adm sent)
  have remoteBound := CredentialDigests.installed (ex := ex) adm remoteStore
  have identity1 := CredentialDigests.certMatches valid sent R[43].premises[1] (List.getElem_mem ..) rfl localBound
    (c := v τ "certI") (parts (parts (parts (parts whole).2).2).2).1.symm rfl
  have identity2 := CredentialDigests.certMatches valid accept R[44].premises[1] (List.getElem_mem ..) rfl remoteBound
    (c := v σ "certR") (parts (parts whole).2).1 rfl
  exact ⟨τ,k,lt,sent,identity1.symm.trans used,identity2,session,transcript⟩

theorem finish45 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[45] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,cls ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[44] τ ∧ pkOf τ "ltkR" = pk ∧
      cls (v τ "somepkI") = pkOf σ "ltkI" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[44].actions[8].args[5].inst τ) = cls (R[45].actions[5].args[5].inst σ) := by
  obtain ⟨_,sec,pubEq⟩ := Credential.honestKey valid honest
  have publicEq := used.trans (pubEq.trans (Msg.cls_app "pk" [ltk]).symm)
  have major := waitingMutual valid adm accept R[45].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl ltk sec publicEq
  have hidden : FinishedKeys.Hidden ex (cls (v σ "handshake_secret")) := Or.inr major
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive45 valid adm accept hidden
  have session := FinishedKeys.secretsAgree (FinishedKeys.data44 valid sent) (FinishedKeys.data45 valid accept) (Or.inr keys)
  have transcript := match45 valid accept sent whole mac
  have nonNull : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
    intro eq
    exact TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "pk") (by decide +kernel)
      [ltk] (by decide : T.sig.hasSym "pk" 1 = true) (eq.symm.trans publicEq)
  have localStore := CredentialDigests.premiseInstalled valid accept R[45].premises[0] (List.getElem_mem ..)
    (peer := cls (fresh σ "oidR")) (pk := cls (v σ "somepkR")) (digest := cls (v σ "digestR")) rfl nonNull
  have localBound := CredentialDigests.installed (ex := ex) adm localStore
  have remoteStore := CredentialDigests.premiseInstalled valid sent R[44].premises[0] (List.getElem_mem ..)
    (peer := cls (fresh τ "oidI")) (pk := cls (v τ "somepkI")) (digest := cls (v τ "digest_init")) rfl (CredentialDigests.check44 valid adm sent)
  have remoteBound := CredentialDigests.installed (ex := ex) adm remoteStore
  have identity1 := CredentialDigests.certMatches valid sent R[44].premises[1] (List.getElem_mem ..) rfl localBound
    (c := v τ "certR") (parts (parts whole).2).1.symm rfl
  have identity2 := CredentialDigests.certMatches valid accept R[45].premises[1] (List.getElem_mem ..) rfl remoteBound
    (c := v σ "certI") (parts (parts (parts whole).2).2).2 rfl
  exact ⟨τ,k,lt,sent,identity1.symm.trans used,identity2,session,transcript⟩

theorem mutual_authentication.proof : composition_spdm_fix.mutual_authentication := by
  rintro tr adm θ _ sid _ tid _ pk1 _ pk _ secret _ owner _ ltk _ transcript _ role _ t u ⟨commit,honest⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "CommitMutAuth" [cls sid,cls tid,cls pk1,cls pk,cls secret,cls transcript,cls role]) commit
  change ex.trace.actionOccursAt (row "Honest" [cls owner,cls ltk,cls pk]) t at honest
  change ep ∈ [(R[44],R[44].actions[9]),(R[45],R[45].actions[5])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have used : cls (v σ "somepkI") = cls pk := Option.some.inj (FinishedKeys.column same 3)
    obtain ⟨τ,k,lt,sent,peer,partner,ss,bag⟩ := finish44 valid adm fire honest used
    have own : pkOf σ "ltkR" = cls pk1 := Option.some.inj (FinishedKeys.column same 2)
    have roleEq : cls (.pub "Resp".toUTF8) = cls role := Option.some.inj (FinishedKeys.column same 6)
    have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (FinishedKeys.column same 4))
    have recEq := bag.trans (show cls (R[44].actions[9].args[5].inst σ) = cls transcript from Option.some.inj (FinishedKeys.column same 5))
    let prior := sent.firingAt valid
    have act := prior.action R[43].actions[6] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuth" [cls (fresh τ "sid"),cls (fresh τ "tid"),pkOf τ "ltkI",
      cls (v τ "somepkR"),cls (v τ "handshake_secret"),cls (R[43].actions[6].args[5].inst τ),cls (.pub "Init".toUTF8)]) _ at act
    rw [peer,partner,own,secretEq,recEq] at act
    refine ⟨fresh τ "sid",Credential.freshBuilt sent _,fresh τ "tid",Credential.freshBuilt sent _,.pub "Init".toUTF8,(Value.pub "Init").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have mismatch : cls (.pub "Resp".toUTF8) = cls (.pub "Init".toUTF8) := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : "Resp" ≠ "Init") (literals _ _ mismatch)
  · have used : cls (v σ "somepkR") = cls pk := Option.some.inj (FinishedKeys.column same 3)
    obtain ⟨τ,k,lt,sent,peer,partner,ss,bag⟩ := finish45 valid adm fire honest used
    have own : pkOf σ "ltkI" = cls pk1 := Option.some.inj (FinishedKeys.column same 2)
    have roleEq : cls (.pub "Init".toUTF8) = cls role := Option.some.inj (FinishedKeys.column same 6)
    have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (FinishedKeys.column same 4))
    have recEq := bag.trans (show cls (R[45].actions[5].args[5].inst σ) = cls transcript from Option.some.inj (FinishedKeys.column same 5))
    let prior := sent.firingAt valid
    have act := prior.action R[44].actions[8] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuth" [cls (fresh τ "sid"),cls (fresh τ "tidR"),pkOf τ "ltkR",
      cls (v τ "somepkI"),cls (v τ "handshake_secret"),cls (R[44].actions[8].args[5].inst τ),cls (.pub "Resp".toUTF8)]) _ at act
    rw [peer,partner,own,secretEq,recEq] at act
    refine ⟨fresh τ "sid",Credential.freshBuilt sent _,fresh τ "tidR",Credential.freshBuilt sent _,.pub "Resp".toUTF8,(Value.pub "Resp").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have mismatch : cls (.pub "Init".toUTF8) = cls (.pub "Resp".toUTF8) := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : "Init" ≠ "Resp") (literals _ _ mismatch)

#tamarin_check_axioms mutual_authentication.proof

theorem mutual_authentication_weak.proof : composition_spdm_fix.mutual_authentication_weak := by
  intro tr adm θ sorted sid hsid tid htid pk1 hp1 peer hpeer secret hs owner ho ltk hl transcript ht role hr i j seen
  obtain ⟨sid2,hsid2,tid2,htid2,role2,hr2,t,lt,_,running⟩ :=
    mutual_authentication.proof tr adm θ sorted sid hsid tid htid pk1 hp1 peer hpeer secret hs owner ho ltk hl transcript ht role hr i j seen
  exact ⟨sid2,hsid2,tid2,htid2,pk1,hp1,role2,hr2,t,lt,running⟩

#tamarin_check_axioms mutual_authentication_weak.proof
end composition_spdm_fix.FinishAgreement
