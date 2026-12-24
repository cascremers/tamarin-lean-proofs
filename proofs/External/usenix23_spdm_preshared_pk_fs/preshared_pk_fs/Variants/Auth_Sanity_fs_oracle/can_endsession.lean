import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.can_endsession
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.ApplicationLaws

open Tamarin.Semantics.GroundExecution spdm_pk_auth.Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem spdm_pk_fs.can_endsession.proof : spdm_pk_fs.can_endsession := by
  refine ⟨actionsTrace (T := sourceTheory) (witness ++ closing), ?_, spdm_pk_auth.can_endsession.onTrace⟩
  apply spdm_pk_fs.Exchange.extendFs closing spdm_pk_auth.can_endsession.allowed rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro θ _ x _ t u ⟨a,b⟩
  exact once a b (by decide +kernel)

#tamarin_check_axioms spdm_pk_fs.can_endsession.proof
