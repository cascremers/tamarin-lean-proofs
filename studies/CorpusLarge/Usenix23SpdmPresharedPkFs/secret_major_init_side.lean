import CorpusLarge.Usenix23SpdmPresharedPkAuth.secret_major_init_side
import CorpusLarge.Usenix23SpdmPresharedPkFs.Unrestricted

theorem spdm_pk_fs.secret_major_init_side.proof : spdm_pk_fs.secret_major_init_side := by
  intro tr adm
  exact spdm_pk_auth.secret_major_init_side.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.secret_major_init_side.proof
