import External.tls13_draft10.proof_partial_mutual_secrets.TicketSessions

namespace TLS_13_secrets.psk_helper
open Tamarin.Semantics GroundExecution ServerCredentials CachedConfig TicketOrigin TicketTranscripts TicketSessions
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem agrees {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (client : Execution.Fired T ex i R[23] σ) (server : Execution.Fired T ex j R[24] τ)
    (same : cls (v σ "rs") = cls (v τ "rs")) : cls (pub σ "S") = cls (pub τ "S") := by
  induction i using Nat.strongRecOn generalizing j σ τ with
  | ind i ih =>
    rcases ofUse valid (client := true) client with gen | ticket
    · obtain ⟨ψ,k,_,issued,who,secret⟩ := gen
      rcases ofUse valid (client := false) server with ⟨ρ,l,_,other,owner,key⟩ | ⟨ρ,_,_,_,_,key⟩
      · have equal := issued.sameAllocation other valid (by decide +kernel) ((secret.trans same).trans key.symm)
          (List.mem_map_of_mem (f := Fact.inst E ψ) (List.getElem_mem (l := R[22].premises) (n := 1) (by decide)))
          (List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (l := R[22].premises) (n := 1) (by decide)))
        have id := congrArg (fun r : GroundRuleInstance FV PV E => r.actions[0]?.bind (fun f => f.args[0]?)) equal
        exact (who.symm.trans (Option.some.inj id)).trans owner
      · exact False.elim (freshNeTicket issued ρ ((secret.trans same).trans key.symm))
    · obtain ⟨ψ,k,earlier,issued,who,secret⟩ := ticket
      rcases ofUse valid (client := false) server with ⟨ρ,_,_,reg,_,key⟩ | ⟨ρ,l,_,other,owner,key⟩
      · exact False.elim (freshNeTicket reg ψ ((key.trans same.symm).trans secret.symm))
      · have ⟨ss,transcript⟩ := fields ((secret.trans same).trans key.symm)
        have left : Session ex true k (cls (pub ψ "S")) (cls (v ψ "ss")) (cls (v ψ "messages")) :=
          state valid issued R[17].premises[0] (List.getElem_mem ..) (by decide +kernel)
        have right : Session ex false l (cls (pub ρ "S")) (cls (v ρ "ss")) (cls (v ρ "messages")) :=
          state valid other R[16].premises[0] (List.getElem_mem ..) (by decide +kernel)
        apply who.symm.trans
        apply Eq.trans _ owner
        rcases left with ⟨gc,mc⟩ | priorC
        · rcases right with ⟨_,ms⟩ | priorS
          · exact TicketTranscripts.sameOwner valid mc ms transcript
          · exact False.elim (notGroup valid priorS (ss ▸ gc))
        · rcases right with ⟨gs,_⟩ | priorS
          · exact False.elim (notGroup valid priorC (ss.symm ▸ gs))
          · obtain ⟨κ,n,lt,used,peer,rs⟩ := priorC
            obtain ⟨χ,m,_,selected,id,rs'⟩ := priorS
            exact (peer.symm.trans (ih n (Nat.lt_trans lt earlier) used selected ((rs.trans ss).trans rs'.symm))).trans id

theorem proof : TLS_13_secrets.psk_helper := by
  rintro tr adm θ _ actor _ actor2 _ id _ id2 _ peer _ peer2 _ rs _ auth _ auth2 _ t u ⟨c,s⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "UsePSK" [cls actor,cls id,cls peer,cls rs,cls (lit "client"),cls auth]) c
  obtain ⟨ep',he',τ,j,other,_,eq'⟩ := Execution.fired_of_action valid
    (f := row "UsePSK" [cls actor2,cls id2,cls peer2,cls rs,cls (lit "server"),cls auth2]) s
  change ep ∈ [(R[23],R[23].actions[0]),(R[24],R[24].actions[0])] at he
  change ep' ∈ [(R[23],R[23].actions[0]),(R[24],R[24].actions[0])] at he'
  have distinct : cls (lit "client") ≠ cls (lit "server") := fun h =>
    (by decide : "client" ≠ "server") (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl h)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he he'
  rcases he with rfl | rfl
  · rcases he' with rfl | rfl
    · exact False.elim (distinct (Option.some.inj (col eq' 4)))
    · have shared : cls (v σ "rs") = cls (v τ "rs") := (Option.some.inj (col eq 3)).trans (Option.some.inj (col eq' 3)).symm
      exact Msg.cls_eq_iff.mp (((Option.some.inj (col eq' 0)).symm.trans (agrees valid fire other shared).symm).trans (Option.some.inj (col eq 2)))
  · exact False.elim (distinct (Option.some.inj (col eq 4)).symm)

#tamarin_check_axioms proof
end TLS_13_secrets.psk_helper
