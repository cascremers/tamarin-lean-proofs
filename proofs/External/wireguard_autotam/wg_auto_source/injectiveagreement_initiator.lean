import External.wireguard_autotam.wg_auto_source.noninjectiveagreement_initiator
import External.wireguard_autotam.wg_auto_source.TrafficKeyUniqueness

namespace Wireguard.injectiveagreement_initiator
open Tamarin.Semantics StaticDH TrafficKeyUniqueness

theorem proof : Wireguard.injectiveagreement_initiator := by
  intro tr adm θ hv sock hs sk hk pi hi pr hr sid hsid src hsrc ki hki kr hkr cnt hc idx hx t seen
  rcases noninjectiveagreement_initiator.proof tr adm θ hv sock hs sk hk pi hi pr hr sid hsid src hsrc
    ki hki kr hkr cnt hc idx hx t seen with witness | leak
  case inr => exact Or.inr leak
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row event [cls sock,cls sk,cls pi,cls pr,cls sid,cls src,cls ki,cls kr,cls cnt,cls idx]) t at seen
  refine Or.inl ⟨witness,?_,?_⟩
  · rintro ⟨sock',_,sk',_,sid',_,src',_,ki',_,cnt',_,idx',_,u,other,different⟩
    change ex.trace.actionOccursAt (row event [cls sock',cls sk',cls pi,cls pr,cls sid',cls src',cls ki',cls kr,cls cnt',cls idx']) u at other
    exact different (unique valid seen other (.inr rfl))
  · rintro ⟨sock',_,sk',_,sid',_,src',_,kr',_,cnt',_,idx',_,u,other,different⟩
    change ex.trace.actionOccursAt (row event [cls sock',cls sk',cls pi,cls pr,cls sid',cls src',cls ki,cls kr',cls cnt',cls idx']) u at other
    exact different (unique valid seen other (.inl rfl))

#tamarin_check_axioms proof
end Wireguard.injectiveagreement_initiator
