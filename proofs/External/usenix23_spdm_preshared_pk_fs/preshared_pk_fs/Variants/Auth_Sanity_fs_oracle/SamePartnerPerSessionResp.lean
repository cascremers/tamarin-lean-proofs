import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Partners

namespace spdm_pk_fs.SamePartnerPerSessionResp
open Tamarin.Semantics Partners

theorem proof : spdm_pk_fs.SamePartnerPerSessionResp := by
  intro tr adm θ _ sid _ tid _ b _ c _ i _ j _ r _ s _ a _ x _ d _ y _ t u ⟨left,right⟩
  have ok : checked "OwnKeyUpdateR" = true := by decide +kernel
  obtain ⟨_,_,first⟩ := start adm.1 "OwnKeyUpdateR" ok left
  obtain ⟨_,_,second⟩ := start adm.1 "OwnKeyUpdateR" ok right
  obtain ⟨hi,hr,hb⟩ := unique adm.1 first second
  exact ⟨Msg.cls_eq_iff.mp hi,Msg.cls_eq_iff.mp hr,Msg.cls_eq_iff.mp hb⟩

#tamarin_check_axioms proof
end spdm_pk_fs.SamePartnerPerSessionResp
