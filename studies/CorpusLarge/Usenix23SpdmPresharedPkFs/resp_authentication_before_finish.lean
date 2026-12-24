import CorpusLarge.Usenix23SpdmPresharedPkAuth.resp_authentication_before_finish
import CorpusLarge.Usenix23SpdmPresharedPkFs.Unrestricted

theorem spdm_pk_fs.resp_authentication_before_finish.proof : spdm_pk_fs.resp_authentication_before_finish := by
  intro tr adm
  exact spdm_pk_auth.resp_authentication_before_finish.proof tr (spdm_pk_fs.unrestricted adm)

#tamarin_check_axioms spdm_pk_fs.resp_authentication_before_finish.proof
