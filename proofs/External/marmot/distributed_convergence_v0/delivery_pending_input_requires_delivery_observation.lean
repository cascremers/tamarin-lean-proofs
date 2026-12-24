import External.marmot.distributed_convergence_v0.Arguments

namespace distributed_convergence_v0.delivery_pending_input_requires_delivery_observation
open Tamarin.Semantics CausalPredecessor

private def route : Route :=
  ⟨[⟨"DeliveredInput",false,none⟩, ⟨"ReleasedDelayedInput",false,none⟩],
    [⟨"PendingDeliveryInputToken",false,none⟩], [⟨"DeliveryPendingInput",false,none⟩]⟩

theorem proof : distributed_convergence_v0.delivery_pending_input_requires_delivery_observation := by
  intro tr adm θ _ run _ input _ t seen
  let key := [run.cls distributed_convergence_v0.deep.sig.equations, input.cls distributed_convergence_v0.deep.sig.equations]
  obtain ⟨u, f, occurred, ⟨v,hv,matchKey⟩, earlier⟩ := route.sound (by decide +kernel) key adm.1 seen (matches_full.mpr rfl)
  change v ∈ [⟨"DeliveredInput",false,none⟩, ⟨"ReleasedDelayedInput",false,none⟩] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · obtain rfl := matches_full.mp (show Matches [⟨"DeliveredInput",false,none⟩] key f from ⟨_,.head _,matchKey⟩)
    exact Or.inl ⟨u,occurred,earlier⟩
  · obtain rfl := matches_full.mp (show Matches [⟨"ReleasedDelayedInput",false,none⟩] key f from ⟨_,.head _,matchKey⟩)
    exact Or.inr ⟨u,occurred,earlier⟩

#tamarin_check_axioms proof
end distributed_convergence_v0.delivery_pending_input_requires_delivery_observation
