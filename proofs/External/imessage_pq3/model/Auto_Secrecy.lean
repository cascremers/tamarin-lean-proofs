import External.imessage_pq3.model.SendingExposure

namespace iMessagePQ3.Auto_Secrecy
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets SendingRatchet RegisteredKeys
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem sending {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {t id ix me them m ad}
    (seen : ex.trace.actionOccursAt (row "MessageSent" [id,ix,me,them,m,ad]) t) :
    ∃ s : Send, ∃ i σ, Execution.Fired T ex i s.rule σ ∧ t = ((i+1 : Nat) : Rat) ∧
      [cls (fr σ "id"),cls (s.index.inst σ),cls (pub σ "Me"),cls (pub σ "Them"),cls (fr σ "msg"),cls (pub σ "AD")] =
      [id,ix,me,them,m,ad] := by
  obtain ⟨ep,he,σ,i,fire,tm,e⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[12],R[12].actions[7]),(R[13],R[13].actions[2]),(R[18],R[18].actions[5]),(R[19],R[19].actions[5])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨.start,i,σ,fire,tm,congrArg Fact.args e⟩
  · exact ⟨.symmetric,i,σ,fire,tm,congrArg Fact.args e⟩
  · exact ⟨.withKem,i,σ,fire,tm,congrArg Fact.args e⟩
  · exact ⟨.withoutKem,i,σ,fire,tm,congrArg Fact.args e⟩

private theorem sessionWitness {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {sid a pk t}
    (seen : ex.trace.actionOccursAt (row "RevealECDHKey" [sid,a,pk]) t) :
    ∃ x : M, x.Built T.sig ∧ ex.trace.actionOccursAt (row "RevealECDHKey" [cls x,a,pk]) t := by
  obtain ⟨ep,he,σ,_,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[5],R[5].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have h : cls (fr σ "id") = sid := Option.some.inj (field eq 0)
  exact ⟨fr σ "id",T.built_term AuthenticatedPacket.ok.natsyms fire.sorted (.var ⟨"id",.fresh⟩) rfl,h.symm ▸ seen⟩

theorem proof : iMessagePQ3.Auto_Secrecy := by
  intro tr adm θ _ id _ ix _ me _ them _ message _ ad _ own _ peer _ kem _ enc _ root _ chain _ key _ t ⟨seen,ss⟩
  classical
  by_cases hidden : ¬∃ v, tr.actionOccursAt (row "K" [cls message]) v
  · exact Or.inl hidden
  have known := Classical.not_not.mp hidden
  by_cases leak : ∃ v, tr.actionOccursAt (row "RevealIdentityKey" [cls them]) v ∧ v < t
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl leak)))))
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "MessageSent" [cls id,cls ix,cls me,cls them,cls message,cls ad]) t at seen
  change ex.trace.actionOccursAt (row "SessionSecrets" [cls own,cls peer,cls kem,cls enc,cls root,cls chain,cls key]) t at ss
  obtain ⟨s,i,σ,send,rfl,fields⟩ := sending valid seen
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨idEq,_,meEq,themEq,msgEq,_⟩ := fields
  obtain ⟨v,clear⟩ := known
  have quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i :=
    fun w lt h => leak ⟨w,themEq ▸ h,lt⟩
  have keys := (send.firingAt valid).identify_action "SessionSecrets" rfl s.secrets (by cases s <;> rfl) ss
  have ownEq : cls (secret s 0 σ) = cls own := by cases s <;> exact Option.some.inj (field keys 0)
  have peerEq : cls (secret s 1 σ) = cls peer := by cases s <;> exact Option.some.inj (field keys 1)
  have kemEq : cls (secret s 2 σ) = cls kem := by cases s <;> exact Option.some.inj (field keys 2)
  have pkEq : cls (secret s 3 σ) = cls enc := by cases s <;> exact Option.some.inj (field keys 3)
  have rootEq : cls (secret s 4 σ) = cls root := by cases s <;> exact Option.some.inj (field keys 4)
  have ckEq : cls ((Step.send s).chain.inst σ) = cls chain := by cases s <;> exact Option.some.inj (field keys 5)
  have mkEq : cls (s.key.inst σ) = cls key := by cases s <;> exact Option.some.inj (field keys 6)
  rcases MessageKeyKnowledge.participants valid s send (msgEq.symm ▸ clear) with ⟨u,ρ,use,chainInput⟩ | msgLeak | msgLeak
  case inr.inl => rw [meEq,mkEq] at msgLeak; exact Or.inr (Or.inl msgLeak)
  case inr.inr => rw [themEq,mkEq] at msgLeak; exact Or.inr (Or.inr (Or.inl msgLeak))
  rcases SendingExposure.resolve adm.2 valid s send quiet use chainInput with ⟨j,τ,logged,who,segment⟩ | both
  · have action := (logged.firingAt valid).action R[9].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RevealChainKey" [cls (pub τ "A"),cls (msg τ "ck")]) _ at action
    rw [ckEq] at segment
    have built := logged.sorted (⟨"ck",.msg⟩ : Var)
    have order := segment.order built
    rw [meEq,themEq] at who
    rcases who with h | h <;> rw [h] at action
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨msg τ "ck",built,_,action,order⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨msg τ "ck",built,_,action,order⟩))))
  · rw [idEq,meEq,themEq,ownEq,peerEq,kemEq,pkEq,rootEq] at both
    obtain ⟨dh,kems⟩ := both
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    constructor
    · rcases dh with pq | pre | localKey | ⟨sid,w,e⟩
      · exact Or.inl pq
      · exact Or.inr (Or.inl pre)
      · exact Or.inr (Or.inr (Or.inl localKey))
      · obtain ⟨sid,built,seen⟩ := sessionWitness valid e
        exact Or.inr (Or.inr (Or.inr ⟨sid,built,w,seen⟩))
    · rcases kems with (localKey | peerKey | localPre | peerPre) | ⟨j,τ,logged,who,salt,growth⟩
      · exact Or.inl localKey
      · exact Or.inr (Or.inl peerKey)
      · exact Or.inr (Or.inr (Or.inl localPre))
      · exact Or.inr (Or.inr (Or.inr (Or.inl peerPre)))
      · have action := (logged.firingAt valid).action R[8].actions[1] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "RevealRootKey" [cls (pub τ "A"),cls (msg τ "kemSS"),cls (msg τ "rk")]) _ at action
        rw [salt] at action
        have built := logged.sorted (⟨"rk",.msg⟩ : Var)
        have strict := RootGrowth.proper built growth
        rcases who with h | h <;> rw [h] at action
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨msg τ "rk",built,_,action,strict⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨msg τ "rk",built,_,action,strict⟩))))

#tamarin_check_axioms proof
end iMessagePQ3.Auto_Secrecy
