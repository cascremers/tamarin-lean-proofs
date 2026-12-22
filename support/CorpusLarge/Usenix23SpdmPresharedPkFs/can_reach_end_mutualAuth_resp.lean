import CorpusLarge.Usenix23SpdmPresharedPkAuth.can_reach_end_mutualAuth_resp
import CorpusLarge.Usenix23SpdmPresharedPkFs.ExchangeLaws

open Tamarin.Semantics.GroundExecution

theorem spdm_pk_fs.can_reach_end_mutualAuth_resp.proof : spdm_pk_fs.can_reach_end_mutualAuth_resp :=
  ⟨actionsTrace (T := spdm_pk_auth.Exchange.sourceTheory) spdm_pk_auth.Exchange.witness, spdm_pk_fs.Exchange.admissible,
    spdm_pk_auth.can_reach_end_mutualAuth_resp.onTrace⟩

#tamarin_check_axioms spdm_pk_fs.can_reach_end_mutualAuth_resp.proof
