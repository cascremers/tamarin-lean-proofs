import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ApplicationLaws
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Rotation

namespace spdm_pk_auth.can_keyupdate_init
open Tamarin.Semantics GroundExecution Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem allowed : sourceTheory.IsAdmissibleTrace (actionsTrace (witness ++ rotation)) := by
  apply extend rotation rotationValid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact rotated
  · intro θ _ x _ y _ i _ j _ t h
    exact False.elim (absent (by rfl) h)
  · intro θ _ x _ y _ i _ j _ t h
    exact False.elim (absent (by rfl) h)

theorem onTrace : Models sourceTheory.sig (actionsTrace (witness ++ rotation))
    spdm_pk_auth.can_keyupdate_init.deep.formula := by
  intro θ _
  refine ⟨m229.term, m229.built, m230.term, m230.built, m231.term, m231.built, m232.term, m232.built, m234.term, m234.built, m233.term, m233.built, updated.term, updated.built,
    96, 100,
    ⟨96, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩,
    ⟨100, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩,
    (by decide : (96 : Rat) < 100),
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · rintro ⟨_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · rintro ⟨_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · intro _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)

theorem proof : spdm_pk_auth.can_keyupdate_init :=
  ⟨actionsTrace (witness ++ rotation),allowed,onTrace⟩

#tamarin_check_axioms proof
end spdm_pk_auth.can_keyupdate_init
