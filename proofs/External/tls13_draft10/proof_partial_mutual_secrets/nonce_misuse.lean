import External.tls13_draft10.proof_partial_mutual_secrets.tid_invariant
import TamarinDyLean.ProtocolProofs.DistinctAllocations

namespace TLS_13_secrets.nonce_misuse
open Tamarin.Semantics

theorem proof : TLS_13_secrets.nonce_misuse := by
  intro tr adm θ sorted tid hTid actor _ role _ t event
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "Start" "DH" 0 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "Start" "GenLtk" 0 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "Start" "FreshPSK" 0 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen
  · rintro ⟨other,_,q,seen⟩
    exact Theory.distinct_allocations adm.1 (by decide +kernel) "Start" "SendData" 0 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl event seen

#tamarin_check_axioms proof
end TLS_13_secrets.nonce_misuse

