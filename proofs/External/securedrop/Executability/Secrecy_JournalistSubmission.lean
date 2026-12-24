import External.securedrop.Executability.ReplyRecipient
import External.securedrop.Executability.DecryptionKeys

namespace SecureDrop.Secrecy_JournalistSubmission
open Tamarin.Semantics GroundExecution CipherFields
open SourceKeys (col)
set_option maxHeartbeats 1500000

theorem proof : SecureDrop.Secrecy_JournalistSubmission := by
  intro tr adm θ _ id _ pj _ ej _ nr _ fs _ ps _ m _ time submitted
  by_cases unknown : ¬ ∃ t, tr.actionOccursAt (row "K" [cls m]) t
  · exact .inl (.inl unknown)
  by_cases absent : ¬ ∃ t, tr.actionOccursAt (row "Source" [cls ps]) t
  · exact .inl (.inr absent)
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,send,rfl,fields⟩ := Execution.fired_of_action valid
    (f := row "JournalistSubmission" [cls id,cls pj,cls ej,cls nr,cls ps,cls fs,cls m]) submitted
  change ep ∈ [(R[36],R[36].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have mail : cls (fr σ "id") = cls id := Option.some.inj (col fields 0)
  have eph : cls (msg σ "j_eapke_pk") = cls ej := Option.some.inj (col fields 2)
  have newsroom : cls (pub σ "NR") = cls nr := Option.some.inj (col fields 3)
  have recipient : cls (msg σ "s_apke_pk") = cls ps := Option.some.inj (col fields 4)
  have fetching : cls (FetchOrigin.peer .journalist σ) = cls fs := Option.some.inj (col fields 5)
  have message : cls (fr σ "msg") = cls m := Option.some.inj (col fields 6)
  have source := Classical.not_not.mp absent
  obtain ⟨t,record⟩ := source
  obtain ⟨ep,he,τ,j,issued,_,reg⟩ := Execution.fired_of_action valid record
  change ep ∈ [(R[17],R[17].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have key : cls (pk (PrivateKeys.sourceSecret (fr τ "passphrase"))) = cls ps := Option.some.inj (col reg 0)
  obtain ⟨w,seen⟩ := Classical.not_not.mp unknown
  rw [← message] at seen
  have leak := DecryptionKeys.source valid send issued (key.trans recipient.symm) seen
  rw [recipient] at leak
  apply Or.inr
  by_cases prior : ReplyRecipient.Early ex "Reveal_Source_APKE" (cls ps) i
  · obtain ⟨u,ev,lt⟩ := prior
    exact ⟨u,ev,.inl (.inl (.inl (.inl lt)))⟩
  obtain ⟨u,revealed⟩ := leak
  refine ⟨u,revealed,?_⟩
  by_cases early : ReplyRecipient.Early ex "Reveal_Journalist_EAPKE" (cls ej) i
  · exact .inl (.inl (.inr early))
  by_cases read : ∃ t, ex.trace.actionOccursAt (row "SecureDropInstanceReadAccess" [cls nr]) t
  · exact .inl (.inr read)
  by_cases active : ∃ t, ex.trace.actionOccursAt (row "SecureDropInstanceCompromise" [cls nr]) t
  · exact .inr active
  apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inr
  change FetchAccess.Released ex .journalist (cls id) (cls fs)
  rw [← mail,← fetching]
  apply Classical.byContradiction
  intro noRelease
  obtain ⟨ν,v,registered,fetchKey⟩ := ReplyRecipient.registered adm.2 valid send
    (by rw [recipient]; exact ⟨t,record⟩) (recipient.symm ▸ prior) (eph.symm ▸ early)
  have safe : Mailbox.Uncompromised ex (cls (pub σ "NR")) := fun t ev => active ⟨t,newsroom ▸ ev⟩
  have unread : Mailbox.Unread ex (cls (pub σ "NR")) := fun t ev => read ⟨t,newsroom ▸ ev⟩
  have privateFetch : Mailbox.PrivateFetch ex (cls (pub σ "NR")) (cls (fr σ "id")) :=
    FetchAccess.privateFetch adm.2 valid .journalist send registered fetchKey safe noRelease
  exact Mailbox.hidden valid .journalist send unread safe privateFetch ⟨w,seen⟩

#tamarin_check_axioms proof
end SecureDrop.Secrecy_JournalistSubmission
