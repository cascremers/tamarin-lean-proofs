import External.securedrop.Executability.FetchAccess
import External.securedrop.Executability.DecryptionKeys

namespace SecureDrop.Secrecy_SourceSubmission
open Tamarin.Semantics GroundExecution CipherFields
open SourceKeys (col)
set_option maxHeartbeats 1500000

theorem proof : SecureDrop.Secrecy_SourceSubmission := by
  intro tr adm θ _ id _ fs _ ps _ ej _ nr _ m _ fj _ time submitted
  by_cases unknown : ¬ ∃ t, tr.actionOccursAt (row "K" [cls m]) t
  · exact .inl (.inl (.inl unknown))
  by_cases room : ∃ t, tr.actionOccursAt (row "Reveal_Newsroom_Key" [cls nr]) t ∧ t < time
  · exact .inl (.inl (.inr room))
  by_cases signer : ∃ sk : M, sk.Built T.sig ∧ ∃ t, tr.actionOccursAt (row "Reveal_Journalist_SIG_Key" [cls nr,cls sk]) t ∧ t < time
  · exact .inl (.inr signer)
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,send,rfl,fields⟩ := Execution.fired_of_action valid
    (f := row "SourceSubmission" [cls id,cls fs,cls ps,cls ej,cls fj,cls nr,cls m]) submitted
  change ep ∈ [(R[29],R[29].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  have mail : cls (fr σ "id") = cls id := Option.some.inj (col fields 0)
  have recipient : cls (msg σ "j_eapke_pk") = cls ej := Option.some.inj (col fields 3)
  have fetching : cls (FetchOrigin.peer .source σ) = cls fj := Option.some.inj (col fields 4)
  have newsroom : cls (pub σ "NR") = cls nr := Option.some.inj (col fields 5)
  have message : cls (fr σ "msg") = cls m := Option.some.inj (col fields 6)
  have nrQuiet : RegisteredJournalist.Unrevealed ex.trace (cls (pub σ "NR")) i := by
    intro t prior seen
    exact room ⟨t,newsroom ▸ seen,prior⟩
  have sigQuiet : RegisteredJournalist.SignerUnrevealed ex.trace (cls (pub σ "NR")) i := by
    intro sk hs t prior seen
    exact signer ⟨sk,hs,t,newsroom ▸ seen,prior⟩
  obtain ⟨⟨ν,v,registered,fetchKey⟩,⟨τ,j,issued,ephKey⟩⟩ := SenderCertificates.recipients adm.2 valid send nrQuiet sigQuiet
  obtain ⟨t,seen⟩ := Classical.not_not.mp unknown
  rw [← message] at seen
  have leak := DecryptionKeys.journalist valid send issued ephKey seen
  apply Or.inr
  rw [recipient] at leak
  refine ⟨?_,leak⟩
  by_cases read : ∃ t, ex.trace.actionOccursAt (row "SecureDropInstanceReadAccess" [cls nr]) t
  · exact .inl (.inr read)
  by_cases active : ∃ t, ex.trace.actionOccursAt (row "SecureDropInstanceCompromise" [cls nr]) t
  · exact .inr active
  apply Or.inl ∘ Or.inl
  change FetchAccess.Released ex .source (cls id) (cls fj)
  rw [← mail,← fetching]
  apply Classical.byContradiction
  intro noRelease
  have safe : Mailbox.Uncompromised ex (cls (pub σ "NR")) := fun u ev => active ⟨u,newsroom ▸ ev⟩
  have unread : Mailbox.Unread ex (cls (pub σ "NR")) := fun u ev => read ⟨u,newsroom ▸ ev⟩
  have privateFetch : Mailbox.PrivateFetch ex (cls (pub σ "NR")) (cls (fr σ "id")) := FetchAccess.privateFetch adm.2 valid .source send registered fetchKey.symm safe noRelease
  exact Mailbox.hidden valid .source send unread safe privateFetch ⟨t,seen⟩

#tamarin_check_axioms proof
end SecureDrop.Secrecy_SourceSubmission
