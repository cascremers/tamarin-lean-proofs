import External.wireguard_autotam.wg_auto_source.PeerBinding

namespace Wireguard.noninjectiveagreement_responder
open Tamarin.Semantics StaticDH PeerBinding

theorem proof : Wireguard.noninjectiveagreement_responder := by
  intro tr adm θ _ sock _ sk _ pr _ pi _ sid _ ki _ kr _ index _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases li : Leaked ex (cls pi)
  · exact Or.inr (Or.inl li)
  by_cases lr : Leaked ex (cls pr)
  · exact Or.inr (Or.inr lr)
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "Action_Responder_State1_to_StateSendResponse" [cls sock,cls sk,cls pr,cls pi,cls sid,cls ki,cls kr,cls index]) seen
  change ep ∈ [(R[9],R[9].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,k,_,accepted,link⟩ := fire.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have own : cls (responderPk ρ) = cls pr := (Option.some.inj (col link 2)).trans (Option.some.inj (col eq 2))
  have checked := TagOrigin.checked adm valid accepted R[8].actions[6] (List.getElem_mem ..)
    R[8].actions[6].args[0] R[8].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
  have peer : cls (v ρ "pk_i") = cls pi := checked.trans ((Option.some.inj (col link 3)).trans (Option.some.inj (col eq 3)))
  obtain ⟨τ,j,_,sent,initiator,responder⟩ := sender adm valid accepted (fun h => lr (own ▸ h)) (fun h => li (peer ▸ h))
  have before := sent.firingAt valid
  let arg (n : Fin 16) := R[2].actions[0].args[n.val].inst τ
  have built (n : Fin 16) : (arg n).Built T.sig := T.built_term (by intro h; contradiction) sent.sorted _
    (by revert n; decide +kernel)
  have started := before.action R[2].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Action_Initiator_START_to_NoCookie" [cls (arg 0),cls (arg 1),cls (initiatorPk τ),cls (v τ "pk_r"),cls (arg 4),cls (arg 5),cls (arg 6),cls (arg 7),cls (arg 8),cls (arg 9),cls (arg 10),cls (arg 11),cls (arg 12),cls (arg 13),cls (arg 14),cls (arg 15)]) _ at started
  rw [initiator,peer,responder,own] at started
  exact Or.inl ⟨arg 0,built 0,arg 1,built 1,arg 4,built 4,arg 5,built 5,arg 6,built 6,arg 7,built 7,arg 8,built 8,arg 9,built 9,arg 10,built 10,arg 11,built 11,arg 12,built 12,arg 13,built 13,arg 14,built 14,arg 15,built 15,_,started⟩

#tamarin_check_axioms proof
end Wireguard.noninjectiveagreement_responder
