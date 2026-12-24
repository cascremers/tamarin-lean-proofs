import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics.CausalPredecessor

theorem app_invalidation_disposition_requires_invalidation.proof : app_invalidation_disposition_requires_invalidation := by
  intro tr admissible θ _ _ _ _ _ _ _ _ _ time event
  exact fullPredecessor distributed_convergence_v0.deep "InvalidatedApp" "AppInvalidationDisposition"
    [⟨"AppInvalidationDispositionReady", false, none⟩] (by decide +kernel) admissible.1 event

#tamarin_check_axioms app_invalidation_disposition_requires_invalidation.proof
end distributed_convergence_v0
