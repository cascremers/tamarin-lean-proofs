import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics.CausalPredecessor

theorem released_queued_outbound_requires_prior_queue.proof : released_queued_outbound_requires_prior_queue := by
  intro tr admissible θ _ _ _ _ _ _ _ time event
  exact fullPredecessor distributed_convergence_v0.deep "QueuedOutbound" "ReleasedQueuedOutbound"
    [⟨"QueuedState", false, none⟩] (by decide +kernel) admissible.1 event

#tamarin_check_axioms released_queued_outbound_requires_prior_queue.proof
end distributed_convergence_v0
