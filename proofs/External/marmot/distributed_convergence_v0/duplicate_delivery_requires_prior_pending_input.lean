import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics.CausalPredecessor

theorem duplicate_delivery_requires_prior_pending_input.proof : duplicate_delivery_requires_prior_pending_input := by
  intro tr admissible θ _ _ _ _ _ time event
  exact fullPredecessor distributed_convergence_v0.deep "DeliveryPendingInput" "DuplicateDeliveryIgnored"
    [⟨"DeliveryPendingInputState", true, none⟩] (by decide +kernel) admissible.1 event

#tamarin_check_axioms duplicate_delivery_requires_prior_pending_input.proof
end distributed_convergence_v0
