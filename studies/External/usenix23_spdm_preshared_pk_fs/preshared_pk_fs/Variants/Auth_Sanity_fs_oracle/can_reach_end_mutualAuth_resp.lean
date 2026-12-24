import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.can_reach_end_mutualAuth_resp
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.ExchangeLaws

open Tamarin.Semantics.GroundExecution

theorem spdm_pk_fs.can_reach_end_mutualAuth_resp.proof : spdm_pk_fs.can_reach_end_mutualAuth_resp :=
  ⟨actionsTrace (T := spdm_pk_auth.Exchange.sourceTheory) spdm_pk_auth.Exchange.witness, spdm_pk_fs.Exchange.admissible,
    spdm_pk_auth.can_reach_end_mutualAuth_resp.onTrace⟩

#tamarin_check_axioms spdm_pk_fs.can_reach_end_mutualAuth_resp.proof
