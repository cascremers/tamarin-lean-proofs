import External.wireguard_autotam.wg_auto_source.HandshakeKeys
import External.wireguard_autotam.wg_auto_source.NetworkKnowledge

namespace Wireguard.weaksecrecy_initiator_recv
open Tamarin.Semantics StaticDH HandshakeKeys

theorem proof : Wireguard.weaksecrecy_initiator_recv := by
  intro tr adm θ _ sock _ sk _ pi _ pr _ sid _ src _ ki _ kr _ counter _ spi _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases li : Leaked ex (cls pi)
  · exact Or.inr (Or.inl li)
  by_cases lr : Leaked ex (cls pr)
  · exact Or.inr (Or.inr lr)
  left
  rintro ⟨u,known⟩
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "Action_Initiator_NoCookie_to_ComputeKeys" [cls sock,cls sk,cls pi,cls pr,cls sid,cls src,cls ki,cls kr,cls counter,cls spi]) seen
  change ep ∈ [(R[3],R[3].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have own : cls (v σ "pk_i") = cls pi := Option.some.inj (col eq 2)
  have peer : cls (v σ "pk_r") = cls pr := Option.some.inj (col eq 3)
  have hidden := (initiator valid fire (fun h => li (own ▸ h)) (fun h => lr (peer ▸ h))).2
  have secret : Marked ex kr := transfer (Option.some.inj (col eq 7)) hidden
  exact Bool.noConfusion (secret.symm.trans ((NetworkFields.network valid (x := cls kr) known []).2))

#tamarin_check_axioms proof
end Wireguard.weaksecrecy_initiator_recv
