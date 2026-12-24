import External.wireguard_autotam.wg_auto_source.ResponseBinding

namespace Wireguard.noninjectiveagreement_initiator
open Tamarin.Semantics StaticDH

theorem proof : Wireguard.noninjectiveagreement_initiator := by
  intro tr adm θ _ sock _ sk _ pi _ pr _ sid _ src _ ki _ kr _ cnt _ idx _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases li : Leaked ex (cls pi)
  · exact Or.inr (Or.inl li)
  by_cases lr : Leaked ex (cls pr)
  · exact Or.inr (Or.inr lr)
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "Action_Initiator_NoCookie_to_ComputeKeys" [cls sock,cls sk,cls pi,cls pr,cls sid,cls src,cls ki,cls kr,cls cnt,cls idx]) seen
  change ep ∈ [(R[3],R[3].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have own : cls (v σ "pk_i") = cls pi := Option.some.inj (col eq 2)
  have peer : cls (v σ "pk_r") = cls pr := Option.some.inj (col eq 3)
  obtain ⟨τ,j,_,sent,pki,pkr,keyI,keyR⟩ := ResponseBinding.sender adm valid fire
    (fun h => li (own ▸ h)) (fun h => lr (peer ▸ h))
  let arg (n : Fin 8) := R[9].actions[0].args[n.val].inst τ
  have built (n : Fin 8) : (arg n).Built T.sig := T.built_term (by intro h; contradiction) sent.sorted _
    (by revert n; decide +kernel)
  have responded := (sent.firingAt valid).action R[9].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Action_Responder_State1_to_StateSendResponse"
    [cls (arg 0),cls (arg 1),cls (v τ "pk_r"),cls (v τ "pk_i"),cls (arg 4),
      cls (R[9].actions[0].args[5].inst τ),cls (R[9].actions[0].args[6].inst τ),cls (arg 7)]) _ at responded
  rw [pkr,peer,pki,own,keyI.trans (Option.some.inj (col eq 6)),keyR.trans (Option.some.inj (col eq 7))] at responded
  exact Or.inl ⟨arg 0,built 0,arg 1,built 1,arg 4,built 4,arg 7,built 7,_,responded⟩

#tamarin_check_axioms proof
end Wireguard.noninjectiveagreement_initiator
