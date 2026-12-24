import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.secret_major_resp_side
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Unrestricted

theorem spdm_pk_fs.secret_major_resp_side.proof : spdm_pk_fs.secret_major_resp_side := by
  intro tr adm
  exact spdm_pk_auth.secret_major_resp_side.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.secret_major_resp_side.proof
