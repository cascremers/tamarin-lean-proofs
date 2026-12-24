import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ApplicationLaws
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Delivery

namespace spdm_pk_auth.can_send_receive_message
open Tamarin.Semantics GroundExecution Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem allowed : sourceTheory.IsAdmissibleTrace (actionsTrace (witness ++ delivery)) := by
  apply extend delivery deliveryValid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact noUpdates delivery (by decide +kernel)
  · intro θ _ x _ y _ i _ j _ t h
    exact False.elim (absent (by rfl) h)
  · intro θ _ x _ y _ i _ j _ t h
    exact False.elim (absent (by rfl) h)

theorem onTrace : Models sourceTheory.sig (actionsTrace (witness ++ delivery))
    spdm_pk_auth.can_send_receive_message.deep.formula := by
  intro θ _
  refine ⟨m231.term, m231.built, m232.term, m232.built, m229.term, m229.built, m230.term, m230.built, m90.term, m90.built, m64.term, m64.built, m187.term, m187.built, cipher.term, cipher.built,
    96, 99,
    ⟨96, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩,
    ⟨99, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩,
    (by decide : (96 : Rat) < 99),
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
  · rintro ⟨_,_,_,_,_,_,_,_,_,seen⟩
    exact absent (by rfl) seen
  · rintro ⟨_,_,_,_,_,_,_,_,_,seen⟩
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

theorem proof : spdm_pk_auth.can_send_receive_message :=
  ⟨actionsTrace (witness ++ delivery),allowed,onTrace⟩

#tamarin_check_axioms proof
end spdm_pk_auth.can_send_receive_message
