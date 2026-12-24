import External.marmot.distributed_convergence_v0.FixtureInvariant
import TamarinDyLean.ProtocolProofs.PrefixBudget

namespace distributed_convergence_v0.delivery_pending_input_is_deduplicated
open Tamarin.Semantics PrefixBudget Fixtures

private def flow : Flow :=
  ⟨["DirectDeliveryInputToken", "DelayedDeliveryInputToken", "PendingDeliveryInputToken"], "DeliveryPendingInput", 2, ⟨"run",.fresh⟩⟩

theorem proof : distributed_convergence_v0.delivery_pending_input_is_deduplicated := by
  intro tr adm θ _ run _ input _ i j observed
  exact flow.uniqueTime (T := distributed_convergence_v0.deep) (by decide +kernel) (by decide +kernel) lit_inj
    adm.1 (cls run) [cls input]
    (f := ⟨"DeliveryPendingInput", false, [cls run, cls input]⟩)
    (h := ⟨"DeliveryPendingInput", false, [cls run, cls input]⟩)
    rfl rfl rfl rfl observed.1 observed.2

#tamarin_check_axioms proof
end distributed_convergence_v0.delivery_pending_input_is_deduplicated
