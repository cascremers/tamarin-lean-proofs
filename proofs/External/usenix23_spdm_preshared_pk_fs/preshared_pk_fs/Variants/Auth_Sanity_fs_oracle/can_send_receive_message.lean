import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.can_send_receive_message
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.ApplicationLaws

open Tamarin.Semantics.GroundExecution spdm_pk_auth.Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem spdm_pk_fs.can_send_receive_message.proof : spdm_pk_fs.can_send_receive_message := by
  refine ⟨actionsTrace (T := sourceTheory) (witness ++ delivery), ?_, spdm_pk_auth.can_send_receive_message.onTrace⟩
  apply spdm_pk_fs.Exchange.extendFs delivery spdm_pk_auth.can_send_receive_message.allowed rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro θ _ x _ t u ⟨a,b⟩
  exact twoRows a b 95 98 (.pub "Send".toUTF8) (.pub "Receive".toUTF8) rfl
    (spdm_pk_auth.distinctFreeMessages _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms spdm_pk_fs.can_send_receive_message.proof
