import External.imessage_pq3.model.KeyOrigin

namespace iMessagePQ3.Auto_ECDHSkOrigin
open Tamarin.Semantics SessionIndex SessionEvents KeyOrigin

theorem proof : iMessagePQ3.Auto_ECDHSkOrigin := by
  intro tr adm θ _ msg_id _ msg_li _ msg_me _ msg_them _ msg_myPk _ msg_a _ msg_b _ msg_c _ msg_d _ msg_e _ msg_f _ msg_g _ msg_h _ msg_i _ msg_j _ msg_k _ time_t ⟨session,used⟩
  rcases dhAt adm.1 session used with ⟨u,generated,le⟩ | prior
  · left
    refine ⟨u,generated,?_⟩
    change u ≤ time_t at le
    change u < time_t ∨ u = time_t
    grind only
  · exact Or.inr prior

#tamarin_check_axioms proof
end iMessagePQ3.Auto_ECDHSkOrigin
