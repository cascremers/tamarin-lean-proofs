import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ApplicationLaws
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Closing

namespace spdm_pk_auth.can_endsession
open Tamarin.Semantics GroundExecution Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem allowed : sourceTheory.IsAdmissibleTrace (actionsTrace (witness ++ closing)) := by
  apply extend closing closingValid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact noUpdates closing (by decide +kernel)
  · exact closedR
  · exact closedI

theorem onTrace : Models sourceTheory.sig (actionsTrace (witness ++ closing))
    spdm_pk_auth.can_endsession.deep.formula := by
  intro θ _
  refine ⟨m231.term, m231.built, m232.term, m232.built, m229.term, m229.built, m230.term, m230.built, m90.term, m90.built, m64.term, m64.built,
    96, 99, 101,
    ⟨96, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩,
    ⟨99, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩,
    ⟨101, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩,
    (by decide : (96 : Rat) < 99),
    (by decide : (99 : Rat) < 101),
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

theorem proof : spdm_pk_auth.can_endsession :=
  ⟨actionsTrace (witness ++ closing),allowed,onTrace⟩

#tamarin_check_axioms proof
end spdm_pk_auth.can_endsession
