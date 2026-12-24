import External.tls13_draft10.proof_partial_mutual_secrets.tid_invariant
import TamarinDyLean.ProtocolProofs.DistinctAllocations

namespace TLS_13_secrets.data_misuse
open Tamarin.Semantics

theorem proof : TLS_13_secrets.data_misuse := by
  intro tr adm θ sorted tid _ x hx t event
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "SendData" "DH" 1 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "SendData" "GenLtk" 1 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "SendData" "FreshPSK" 1 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen
  · rintro ⟨actor,ha,role,hr,q,seen⟩
    obtain ⟨p,previous,_⟩ := TLS_13_secrets.tid_invariant.proof tr adm θ sorted x hx actor ha role hr q seen
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "SendData" "Start" 1 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event previous

#tamarin_check_axioms proof
end TLS_13_secrets.data_misuse

