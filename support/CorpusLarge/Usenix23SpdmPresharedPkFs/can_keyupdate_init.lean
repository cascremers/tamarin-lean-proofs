import CorpusLarge.Usenix23SpdmPresharedPkAuth.can_keyupdate_init
import CorpusLarge.Usenix23SpdmPresharedPkFs.ApplicationLaws

open Tamarin.Semantics.GroundExecution spdm_pk_auth.Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem spdm_pk_fs.can_keyupdate_init.proof : spdm_pk_fs.can_keyupdate_init := by
  refine ⟨actionsTrace (T := sourceTheory) (witness ++ rotation), ?_, spdm_pk_auth.can_keyupdate_init.onTrace⟩
  apply spdm_pk_fs.Exchange.extendFs rotation spdm_pk_auth.can_keyupdate_init.allowed rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro θ _ x _ t u ⟨a,b⟩
  exact once a b (by decide +kernel)

#tamarin_check_axioms spdm_pk_fs.can_keyupdate_init.proof
