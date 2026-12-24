import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ExchangeLaws

namespace spdm_pk_auth.can_reach_ke_rec_init
open Tamarin.Semantics GroundExecution Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem onTrace : Models sourceTheory.sig (actionsTrace witness) spdm_pk_auth.can_reach_ke_rec_init.deep.formula := by
  intro θ _
  refine ⟨m231.term, m231.built, m229.term, m229.built, m90.term, m90.built, m64.term, m64.built, m79.term, m79.built,
    61, 76, 85,
    ⟨61, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩,
    ⟨76, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩,
    ⟨85, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩,
    (by decide : (61 : Rat) < 76),
    (by decide : (76 : Rat) < 85),
    ?_,
    ?_,
    ?_,
    ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)

theorem proof : spdm_pk_auth.can_reach_ke_rec_init := ⟨actionsTrace witness,admissible,onTrace⟩

#tamarin_check_axioms proof
end spdm_pk_auth.can_reach_ke_rec_init
