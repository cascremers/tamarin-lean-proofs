import CorpusLarge.Usenix23SpdmPresharedPkAuth.mutual_authentication
import CorpusLarge.Usenix23SpdmPresharedPkFs.Unrestricted

theorem spdm_pk_fs.mutual_authentication.proof : spdm_pk_fs.mutual_authentication := by
  intro tr adm
  exact spdm_pk_auth.mutual_authentication.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.mutual_authentication.proof
