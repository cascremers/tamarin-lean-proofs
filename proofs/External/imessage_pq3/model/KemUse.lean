import External.imessage_pq3.model.RootPhases

namespace iMessagePQ3.KemUse
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews KemAgreement KemPrivate KemProtection RootPhases
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def KeyDisclosure (ex : Exe) (me them pk : Q) :=
  (∃ t, ex.trace.actionOccursAt (row "RevealKemKey" [me,pk]) t) ∨
  (∃ t, ex.trace.actionOccursAt (row "RevealKemKey" [them,pk]) t) ∨
  (∃ t, ex.trace.actionOccursAt (row "RevealKemPreKey" [me,pk]) t) ∨
   ∃ t, ex.trace.actionOccursAt (row "RevealKemPreKey" [them,pk]) t

structure Source (ex : Exe) (me them ss pk : Q) where
  recipient : Issued ex
  owner : recipient.who = me ∨ recipient.who = them
  pubKey : recipient.pk = pk
  kind : Encapsulation
  index : Nat
  env : GSubst FV PV
  issued : Execution.Fired T ex index kind.rule env
  secret : cls (fr env "kemSS") = ss
  addressed : cls (msg env "theirKemPk") = pk

theorem Source.salt {ex : Exe} {me them ss pk} (s : Source ex me them ss pk) : RatchetInputs.Salt ss := by
  obtain ⟨n,h⟩ := (show ∃ n, fr s.env "kemSS" = .fresh n from s.issued.sorted ⟨"kemSS",.fresh⟩)
  rw [← s.secret,h]
  exact .fresh _

theorem Source.disclose {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {me them ss pk}
    (s : Source ex me them ss pk) (input : RatchetDerivation.Input ex ss) : KeyDisclosure ex me them pk := by
  obtain ⟨u,ρ,dec,key⟩ := decapsulation valid s.kind s.issued (s.secret.symm ▸ input)
  obtain ⟨t,reveal⟩ := disclosed valid s.recipient dec ((key.trans s.addressed).trans s.pubKey.symm)
  rw [s.pubKey] at reveal
  cases h : s.recipient.kind with
  | registration =>
    rw [h] at reveal
    rcases s.owner with e | e <;> rw [e] at reveal
    · exact Or.inr (Or.inr (Or.inl ⟨t,reveal⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,reveal⟩))
  | ephemeral =>
    rw [h] at reveal
    rcases s.owner with e | e <;> rw [e] at reveal
    · exact Or.inl ⟨t,reveal⟩
    · exact Or.inr (Or.inl ⟨t,reveal⟩)

theorem sent {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Encapsulation) {i σ} (issue : Execution.Fired T ex i h.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    Nonempty (Source ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (fr σ "kemSS")) (cls (msg σ "theirKemPk"))) := by
  obtain ⟨a,who,pk⟩ := KemRecipients.peer adm valid h issue quiet
  exact ⟨⟨a,Or.inr who,pk,h,i,σ,issue,rfl,rfl⟩⟩

theorem received {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Decapsulation) {i σ} (issue : Execution.Fired T ex i k.recv.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    Nonempty (Source ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (opened σ)) (cls (KemSeal.publicKey (fr σ "kemSk")))) := by
  obtain ⟨h,u,ρ,issued,ss,pk⟩ := encapsulated adm valid k issue quiet
  have own : OwnKey.Recorded ex.trace ((i+1 : Nat) : Rat) (cls (fr σ "id")) (cls (pub σ "Me")) (cls (pub σ "Them"))
      (cls (KemSeal.publicKey (fr σ "kemSk"))) := by
    have f := issue.firingAt valid
    cases k with
    | start => exact OwnKey.fromUse ⟨ex,valid,rfl⟩ (f.action R[14].actions[7] (List.getElem_mem ..)) (f.action R[14].actions[16] (List.getElem_mem ..))
    | ratchet => exact OwnKey.fromUse ⟨ex,valid,rfl⟩ (f.action R[21].actions[6] (List.getElem_mem ..)) (f.action R[21].actions[13] (List.getElem_mem ..))
  obtain ⟨a,who,key⟩ := KemRecipients.localKey valid _ own
  exact ⟨⟨a,Or.inl who,key,h,u,ρ,issued,ss,pk⟩⟩

end iMessagePQ3.KemUse
