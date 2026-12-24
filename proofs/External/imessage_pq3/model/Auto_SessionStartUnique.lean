import External.imessage_pq3.model.SessionIndex

namespace iMessagePQ3.Auto_SessionStartUnique
open Tamarin.Semantics SessionIndex

theorem proof : iMessagePQ3.Auto_SessionStartUnique := by
  intro tr adm θ _ id _ a1 _ a2 _ b1 _ b2 _ t1 t2 ⟨first,second⟩
  exact Theory.time_of_fresh_consumption adm.1 (by decide +kernel) (cls id)
    (fun _ inst act => consumes inst act) (fun _ inst act => consumes inst act) first second

#tamarin_check_axioms proof
end iMessagePQ3.Auto_SessionStartUnique

