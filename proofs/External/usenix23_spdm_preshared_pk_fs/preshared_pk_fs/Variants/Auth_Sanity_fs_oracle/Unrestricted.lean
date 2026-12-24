import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Theory
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Theory

open Tamarin.Semantics

/-- The forward-secrecy configuration adds six restrictions to the same rules. -/
theorem spdm_pk_fs.unrestricted {tr : Trace FV PV spdm_pk_fs.deep.sig.equations}
    (adm : spdm_pk_fs.deep.IsAdmissibleTrace tr) : spdm_pk_auth.deep.IsAdmissibleTrace tr := by
  refine ⟨adm.1, ?_⟩
  intro r hr
  exact adm.2 r (List.mem_append_left [spdm_pk_fs.singleConversation.deep,
    spdm_pk_fs.singleKeyUpdateInit.deep, spdm_pk_fs.singleKeyUpdateResp.deep,
    spdm_pk_fs.SingleEndSessionRequest.deep, spdm_pk_fs.SingleEndSessionReply.deep,
    spdm_pk_fs.SingleMessage.deep] hr)
