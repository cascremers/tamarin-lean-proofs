import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.mutual_authentication_TLS

namespace spdm_pk_auth.mutual_authentication_weak

theorem proof : spdm_pk_auth.mutual_authentication_weak := by
  intro tr adm θ sorted sid hsid tid htid pk1 hp1 peer hpeer secret hs owner ho ltk hl transcript ht role hr i j seen
  obtain ⟨sid2,hsid2,tid2,htid2,role2,hr2,t,lt,running⟩ :=
    spdm_pk_auth.mutual_authentication_TLS.proof tr adm θ sorted sid hsid tid htid pk1 hp1 peer hpeer secret hs owner ho ltk hl transcript ht role hr i j seen
  exact ⟨sid2,hsid2,tid2,htid2,pk1,hp1,role2,hr2,t,lt,running⟩

#tamarin_check_axioms proof
end spdm_pk_auth.mutual_authentication_weak
