import CorpusLarge.Usenix23SpdmPresharedPkAuth.mutual_authentication_TLS
import CorpusLarge.Usenix23SpdmPresharedPkFs.Unrestricted

theorem spdm_pk_fs.mutual_authentication_TLS.proof : spdm_pk_fs.mutual_authentication_TLS := by
  intro tr adm
  exact spdm_pk_auth.mutual_authentication_TLS.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.mutual_authentication_TLS.proof
