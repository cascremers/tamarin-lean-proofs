import CorpusLarge.Usenix23SpdmPresharedPkAuth.secret_major_init_side_honest
import CorpusLarge.Usenix23SpdmPresharedPkFs.Unrestricted

theorem spdm_pk_fs.secret_major_init_side_honest.proof : spdm_pk_fs.secret_major_init_side_honest := by
  intro tr adm
  exact spdm_pk_auth.secret_major_init_side_honest.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.secret_major_init_side_honest.proof
