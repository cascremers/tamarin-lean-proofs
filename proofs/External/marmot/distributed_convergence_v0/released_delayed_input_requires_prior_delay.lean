import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics.CausalPredecessor

theorem released_delayed_input_requires_prior_delay.proof : released_delayed_input_requires_prior_delay := by
  intro tr admissible θ _ _ _ _ _ time event
  exact fullPredecessor distributed_convergence_v0.deep "DelayedInput" "ReleasedDelayedInput"
    [⟨"DelayedDeliveryInputToken", false, none⟩] (by decide +kernel) admissible.1 event

#tamarin_check_axioms released_delayed_input_requires_prior_delay.proof
end distributed_convergence_v0
