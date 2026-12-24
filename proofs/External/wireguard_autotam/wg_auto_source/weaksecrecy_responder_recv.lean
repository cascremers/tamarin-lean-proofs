import External.wireguard_autotam.wg_auto_source.HandshakeKeys
import External.wireguard_autotam.wg_auto_source.NetworkKnowledge

namespace Wireguard.weaksecrecy_responder_recv
open Tamarin.Semantics StaticDH HandshakeKeys

theorem proof : Wireguard.weaksecrecy_responder_recv := by
  intro tr adm θ _ sock _ sk _ pr _ pi _ sid _ ki _ kr _ index _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases li : Leaked ex (cls pi)
  · exact Or.inr (Or.inl li)
  by_cases lr : Leaked ex (cls pr)
  · exact Or.inr (Or.inr lr)
  left
  rintro ⟨u,known⟩
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "Action_Responder_State1_to_StateSendResponse" [cls sock,cls sk,cls pr,cls pi,cls sid,cls ki,cls kr,cls index]) seen
  change ep ∈ [(R[9],R[9].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have own : cls (v σ "pk_r") = cls pr := Option.some.inj (col eq 2)
  have peer : cls (v σ "pk_i") = cls pi := Option.some.inj (col eq 3)
  have hidden := (responder adm valid fire (fun h => lr (own ▸ h)) (fun h => li (peer ▸ h))).2
  have secret : Marked ex kr := transfer (Option.some.inj (col eq 6)) hidden
  exact Bool.noConfusion (secret.symm.trans ((NetworkFields.network valid (x := cls kr) known []).2))

#tamarin_check_axioms proof
end Wireguard.weaksecrecy_responder_recv
