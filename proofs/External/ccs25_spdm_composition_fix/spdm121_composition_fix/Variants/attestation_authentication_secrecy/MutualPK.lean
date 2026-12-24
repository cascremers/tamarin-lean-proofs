import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.MutualChecks
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishAgreement
namespace composition_spdm_fix.FinishAgreement
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret FinishChecks FinishRecords
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem literals (s t : String) (eq : cls (lit s) = cls (lit t)) : s = t :=
  String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide)
    (a := lit s) (b := lit t) rfl rfl eq))

theorem finish58 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (accept : Execution.Fired T ex i R[58] σ) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[57] τ ∧ pkOf τ "ltkI" = pkOf σ "ltkI" ∧
      pkOf τ "ltkR" = pkOf σ "ltkR" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[57].actions[6].args[5].inst τ) = cls (R[58].actions[8].args[5].inst σ) := by
  obtain ⟨key,sec,pkEq⟩ := Credential.sharedInitiator valid accept R[58].premises[1] (List.getElem_mem ..) rfl
  have hidden := concealed58 valid adm accept sec pkEq
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive58 valid adm accept hidden
  have session := FinishedKeys.secretsAgree (FinishedKeys.data57 valid sent) (FinishedKeys.data58 valid accept) (Or.inl keys)
  have transcript := match58 valid accept sent whole mac
  have responder : pkOf τ "ltkR" = pkOf σ "ltkR" := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts whole).2).1
  have initiator : pkOf τ "ltkI" = pkOf σ "ltkI" := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts (parts (parts whole).2).2).2).1
  exact ⟨τ,k,lt,sent,initiator,responder,session,transcript⟩

theorem finish59 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (accept : Execution.Fired T ex i R[59] σ) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[58] τ ∧ pkOf τ "ltkR" = pkOf σ "ltkR" ∧
      pkOf τ "ltkI" = pkOf σ "ltkI" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[58].actions[7].args[5].inst τ) = cls (R[59].actions[5].args[5].inst σ) := by
  obtain ⟨key,_,_,sec,pkEq⟩ := Credential.sharedKey valid accept R[59].premises[1] (List.getElem_mem ..) rfl
  have major := waitingMutual valid adm accept R[59].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec pkEq
  have hidden : FinishedKeys.Hidden ex (cls (v σ "handshake_secret")) := Or.inr major
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive59 valid adm accept hidden
  have session := FinishedKeys.secretsAgree (FinishedKeys.data58 valid sent) (FinishedKeys.data59 valid accept) (Or.inr keys)
  have transcript := match59 valid accept sent whole mac
  have responder : pkOf τ "ltkR" = pkOf σ "ltkR" := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts whole).2).1
  have initiator : pkOf τ "ltkI" = pkOf σ "ltkI" := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts (parts whole).2).2).2
  exact ⟨τ,k,lt,sent,responder,initiator,session,transcript⟩

theorem mutual_authentication_PK.proof : composition_spdm_fix.mutual_authentication_PK := by
  rintro tr adm θ _ sid _ tid _ pk1 _ pk _ secret _ transcript _ role _ u commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "CommitMutAuthPK" [cls sid,cls tid,cls pk1,cls pk,cls secret,cls transcript,cls role]) commit
  change ep ∈ [(R[58],R[58].actions[8]),(R[59],R[59].actions[5])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have used : pkOf σ "ltkI" = cls pk := Option.some.inj (FinishedKeys.column same 3)
    obtain ⟨τ,k,lt,sent,peer,partner,ss,bag⟩ := finish58 valid adm fire
    have own : pkOf σ "ltkR" = cls pk1 := Option.some.inj (FinishedKeys.column same 2)
    have roleEq : cls (.pub "Resp".toUTF8) = cls role := Option.some.inj (FinishedKeys.column same 6)
    have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (FinishedKeys.column same 4))
    have recEq := bag.trans (show cls (R[58].actions[8].args[5].inst σ) = cls transcript from Option.some.inj (FinishedKeys.column same 5))
    let prior := sent.firingAt valid
    have act := prior.action R[57].actions[6] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuthPK" [cls (fresh τ "sid"),cls (fresh τ "tid"),pkOf τ "ltkI",
      pkOf τ "ltkR",cls (v τ "handshake_secret"),cls (R[57].actions[6].args[5].inst τ),cls (.pub "Init".toUTF8)]) _ at act
    rw [peer,used,partner,own,secretEq,recEq] at act
    refine ⟨fresh τ "sid",Credential.freshBuilt sent _,fresh τ "tid",Credential.freshBuilt sent _,.pub "Init".toUTF8,(Value.pub "Init").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have mismatch : cls (.pub "Resp".toUTF8) = cls (.pub "Init".toUTF8) := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : "Resp" ≠ "Init") (literals _ _ mismatch)
  · have used : pkOf σ "ltkR" = cls pk := Option.some.inj (FinishedKeys.column same 3)
    obtain ⟨τ,k,lt,sent,peer,partner,ss,bag⟩ := finish59 valid adm fire
    have own : pkOf σ "ltkI" = cls pk1 := Option.some.inj (FinishedKeys.column same 2)
    have roleEq : cls (.pub "Init".toUTF8) = cls role := Option.some.inj (FinishedKeys.column same 6)
    have secretEq := ss.trans (show cls (v σ "handshake_secret") = cls secret from Option.some.inj (FinishedKeys.column same 4))
    have recEq := bag.trans (show cls (R[59].actions[5].args[5].inst σ) = cls transcript from Option.some.inj (FinishedKeys.column same 5))
    let prior := sent.firingAt valid
    have act := prior.action R[58].actions[7] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuthPK" [cls (fresh τ "sid"),cls (fresh τ "tidR"),pkOf τ "ltkR",
      pkOf τ "ltkI",cls (v τ "handshake_secret"),cls (R[58].actions[7].args[5].inst τ),cls (.pub "Resp".toUTF8)]) _ at act
    rw [peer,used,partner,own,secretEq,recEq] at act
    refine ⟨fresh τ "sid",Credential.freshBuilt sent _,fresh τ "tidR",Credential.freshBuilt sent _,.pub "Resp".toUTF8,(Value.pub "Resp").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have mismatch : cls (.pub "Init".toUTF8) = cls (.pub "Resp".toUTF8) := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : "Init" ≠ "Resp") (literals _ _ mismatch)

#tamarin_check_axioms mutual_authentication_PK.proof
end composition_spdm_fix.FinishAgreement
