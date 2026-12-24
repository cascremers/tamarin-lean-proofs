import External.marmot.distributed_convergence_v0.Selection
import External.marmot.distributed_convergence_v0.selected_branches_are_eligible

namespace distributed_convergence_v0.opponent_ineligible_selection_requires_stale_opponent
open Tamarin.Semantics Fixtures FiniteRows Selection

theorem proof : distributed_convergence_v0.opponent_ineligible_selection_requires_stale_opponent := by
  intro tr adm θ hθ run hr client hc branch hb t seen
  obtain ⟨u,eligible⟩ := selected_branches_are_eligible.proof tr adm θ hθ run hr client hc branch hb (.pub "opponent_ineligible".toUTF8) (.pub _) t seen
  obtain ⟨ep, he, σ, fire, args⟩ := forReason adm.1 "opponent_ineligible" (by decide) seen
  change ep ∈ [(sourceTheory.rules[49], sourceTheory.rules[49].actions[0]), (sourceTheory.rules[50], sourceTheory.rules[50].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have runEq : cls (σ ⟨"run",.msg⟩) = cls run := (List.cons.inj args).1
    obtain ⟨w,stale,_⟩ := fire.priorMirror sourceTheory.rules[49].premises[3] (List.getElem_mem ..) "StaleBeyondRewind" (by decide +kernel)
    change tr.actionOccursAt ⟨"StaleBeyondRewind",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"right",.msg⟩)]⟩ w at stale
    rw [runEq] at stale
    exact ⟨(σ ⟨"right",.msg⟩),fire.sorted ⟨"right",.msg⟩,u,w,eligible,stale⟩
  · have runEq : cls (σ ⟨"run",.msg⟩) = cls run := (List.cons.inj args).1
    obtain ⟨w,stale,_⟩ := fire.priorMirror sourceTheory.rules[50].premises[3] (List.getElem_mem ..) "StaleBeyondRewind" (by decide +kernel)
    change tr.actionOccursAt ⟨"StaleBeyondRewind",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"left",.msg⟩)]⟩ w at stale
    rw [runEq] at stale
    exact ⟨(σ ⟨"left",.msg⟩),fire.sorted ⟨"left",.msg⟩,u,w,eligible,stale⟩

#tamarin_check_axioms proof
end distributed_convergence_v0.opponent_ineligible_selection_requires_stale_opponent
