import External.marmot.distributed_convergence_v0.DeliveryView

namespace distributed_convergence_v0.delivery_selection_requires_normalized_pending_inputs
open Tamarin.Semantics Fixtures FiniteRows Delivery

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : distributed_convergence_v0.delivery_selection_requires_normalized_pending_inputs := by
  intro tr adm θ _ run _ client _ branch _ reason _ start t both
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 both.2
  have prefixEq := congrArg (fun f : GFact FV PV E => f.args.take 2) same
  change ep ∈ [(sourceTheory.rules[46], sourceTheory.rules[46].actions[0]), (sourceTheory.rules[47], sourceTheory.rules[47].actions[0]), (sourceTheory.rules[48], sourceTheory.rules[48].actions[0]), (sourceTheory.rules[49], sourceTheory.rules[49].actions[0]), (sourceTheory.rules[50], sourceTheory.rules[50].actions[0]), (sourceTheory.rules[51], sourceTheory.rules[51].actions[0]), (sourceTheory.rules[52], sourceTheory.rules[52].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[46].premises[0] (List.getElem_mem ..) (Or.inr rfl) prefixEq
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[47].premises[0] (List.getElem_mem ..) (Or.inr rfl) prefixEq
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[48].premises[0] (List.getElem_mem ..) (Or.inr rfl) prefixEq
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[49].premises[0] (List.getElem_mem ..) (Or.inl rfl) prefixEq
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[50].premises[0] (List.getElem_mem ..) (Or.inl rfl) prefixEq
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[51].premises[0] (List.getElem_mem ..) (Or.inl rfl) prefixEq
  · exact viewOrigin adm.1 fire both.1 sourceTheory.rules[52].premises[0] (List.getElem_mem ..) (Or.inl rfl) prefixEq

#tamarin_check_axioms proof
end distributed_convergence_v0.delivery_selection_requires_normalized_pending_inputs
