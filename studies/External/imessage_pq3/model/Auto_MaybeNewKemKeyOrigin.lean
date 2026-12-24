import External.imessage_pq3.model.KeyOrigin

namespace iMessagePQ3.Auto_MaybeNewKemKeyOrigin
open Tamarin.Semantics SessionIndex SessionEvents KeyOrigin

theorem proof : iMessagePQ3.Auto_MaybeNewKemKeyOrigin := by
  intro tr adm θ _ msg_id _ msg_i _ msg_me _ msg_them _ msg_theirIdPk _ msg_myPk _ msg_theirPk _ msg_ecdhSS _ msg_myKemPk _ msg_maybeTheirKemPk _ msg_newKemPk _ msg_kemSS _ msg_encapPk _ msg_rk _ msg_ck _ msg_mk _ time_t ⟨session,used,noNew⟩
  rcases maybeNewAt adm.1 session used with generated | noKey
  · exact generated.strict noNew
  · exact (none_ne_just msg_newKemPk noKey.symm).elim

#tamarin_check_axioms proof
end iMessagePQ3.Auto_MaybeNewKemKeyOrigin
