import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweResponderAgreementProofs

open DY Tamarin

namespace YahalomLowe

theorem injectiveagreement_B_proof : injectiveagreement_B := by
  intro tr hr lin res A B t i hi
  rcases noninjectiveagreement_B_proof tr hr lin res A B t i hi with ⟨j,run,lt⟩ | compromised
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,q,hq,ne⟩
    obtain ⟨k,na,nb,rfl,_⟩ := ResponderAgreement.prior_candidate hr hi
    obtain ⟨es,rfl,hes⟩ := build_of_reachable ResponderNonce.trace_disjoint hr
    obtain ⟨m,_,hm,_,eqQ,lq⟩ := ResponderNonce.commit_slot hes hq
    obtain ⟨n,_,hn,_,eqI,li⟩ := ResponderNonce.commit_slot hes hi
    obtain rfl := (freshValue_inj₂ (hm.symm.trans hn)).1
    exact ne ((((linear_build ResponderNonce.trace_disjoint es).1 lin) _ _ 0 0 _ _ _ eqQ eqI lq li).1)
  · exact .inr compromised

end YahalomLowe
