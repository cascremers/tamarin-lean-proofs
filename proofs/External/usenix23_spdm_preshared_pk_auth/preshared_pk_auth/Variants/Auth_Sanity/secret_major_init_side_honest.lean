import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.secret_major_init_side

theorem spdm_pk_auth.secret_major_init_side_honest.proof : spdm_pk_auth.secret_major_init_side_honest := by
  intro tr adm θ ht sid hs tid htid i hi r hr pk hp secret hc _ _ _ _ t _ ⟨event,_⟩
  exact spdm_pk_auth.secret_major_init_side.proof tr adm θ ht sid hs tid htid i hi r hr pk hp secret hc t event

#tamarin_check_axioms spdm_pk_auth.secret_major_init_side_honest.proof
