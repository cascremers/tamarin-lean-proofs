import External.imessage_pq3.model.OwnKey

namespace iMessagePQ3.Auto_MyKemKeyOrigin
open Tamarin.Semantics SessionIndex SessionEvents OwnKey

theorem proof : iMessagePQ3.Auto_MyKemKeyOrigin := by
  intro tr adm θ _ msg_id _ msg_i _ msg_me _ msg_them _ msg_theirIdPk _ msg_myPk _ msg_theirPk _ msg_ecdhSS _ msg_myKemPk _ msg_maybeTheirKemPk _ msg_maybeNewKemPk _ msg_kemSS _ msg_encapPk _ msg_rk _ msg_ck _ msg_mk _ time_t ⟨session,used,noGen⟩
  have recorded := fromUse adm.1 session used
  change Recorded tr time_t (cls msg_id) (cls msg_me) (cls msg_them) (cls msg_myKemPk) at recorded
  rcases recorded with gen | pre
  · rw [justClass] at gen
    exact Or.inl (gen.strict noGen)
  · exact Or.inr pre

#tamarin_check_axioms proof
end iMessagePQ3.Auto_MyKemKeyOrigin
