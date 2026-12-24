import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Partners

namespace spdm_pk_fs.SamePartnerPerSession2
open Tamarin.Semantics

theorem proof : spdm_pk_fs.SamePartnerPerSession2 := by
  intro tr adm θ ht sid hs tid htid k hk l hl b hb c hc role hr
    x hx y hy z hz w hw t u ⟨left,right⟩
  have start := StartKey.proof tr adm θ ht tid htid sid hs
  obtain ⟨_,_,_,_,_,_,_,first,_⟩ := start k hk b hb x hx y hy role hr t left
  obtain ⟨_,_,_,_,_,_,_,second,_⟩ := start l hl c hc z hz w hw role hr u right
  exact Msg.cls_eq_iff.mp (Partners.unique adm.1 first second).2.2

#tamarin_check_axioms proof
end spdm_pk_fs.SamePartnerPerSession2
