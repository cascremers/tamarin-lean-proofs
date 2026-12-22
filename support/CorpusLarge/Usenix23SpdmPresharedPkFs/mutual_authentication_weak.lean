import CorpusLarge.Usenix23SpdmPresharedPkAuth.mutual_authentication_weak
import CorpusLarge.Usenix23SpdmPresharedPkFs.Unrestricted

theorem spdm_pk_fs.mutual_authentication_weak.proof : spdm_pk_fs.mutual_authentication_weak := by
  intro tr adm
  exact spdm_pk_auth.mutual_authentication_weak.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.mutual_authentication_weak.proof
