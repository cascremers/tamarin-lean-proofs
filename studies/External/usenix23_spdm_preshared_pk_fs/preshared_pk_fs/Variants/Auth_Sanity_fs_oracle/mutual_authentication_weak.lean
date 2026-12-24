import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.mutual_authentication_weak
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Unrestricted

theorem spdm_pk_fs.mutual_authentication_weak.proof : spdm_pk_fs.mutual_authentication_weak := by
  intro tr adm
  exact spdm_pk_auth.mutual_authentication_weak.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.mutual_authentication_weak.proof
