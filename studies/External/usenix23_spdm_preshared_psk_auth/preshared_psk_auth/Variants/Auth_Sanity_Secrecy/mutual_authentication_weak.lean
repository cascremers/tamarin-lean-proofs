import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.mutual_authentication

namespace spdm_psk_auth.mutual_authentication_weak
set_option maxRecDepth 8192

theorem proof : spdm_psk_auth.mutual_authentication_weak := by
  intro tr adm θ sorted sid hs tid ht secret hk transcript hx role hr t commit
  obtain ⟨s,bs,d,bd,r,br,u,lt,_,act⟩ := mutual_authentication.proof tr adm θ sorted sid hs tid ht secret hk transcript hx role hr t commit
  exact ⟨s,bs,d,bd,r,br,u,lt,act⟩

#tamarin_check_axioms proof
end spdm_psk_auth.mutual_authentication_weak

