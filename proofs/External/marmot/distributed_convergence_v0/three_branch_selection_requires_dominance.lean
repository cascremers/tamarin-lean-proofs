import External.marmot.distributed_convergence_v0.Selection
import External.marmot.distributed_convergence_v0.selected_branches_are_eligible

namespace distributed_convergence_v0.three_branch_selection_requires_dominance
open Tamarin.Semantics Fixtures FiniteRows Selection

theorem proof : distributed_convergence_v0.three_branch_selection_requires_dominance := by
  intro tr adm θ hθ run hr client hc branch hb t seen
  obtain ⟨ep, he, σ, fire, args⟩ := forReason adm.1 "three_branch_max" (by decide) seen
  change ep ∈ [(sourceTheory.rules[46], sourceTheory.rules[46].actions[0]), (sourceTheory.rules[47], sourceTheory.rules[47].actions[0]), (sourceTheory.rules[48], sourceTheory.rules[48].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have runEq : cls (σ ⟨"run",.msg⟩) = cls run := (List.cons.inj args).1
    have branchEq : cls (σ ⟨"winner",.msg⟩) = cls branch := (List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1
    obtain ⟨prior1,better1,early1⟩ := fire.priorMirror sourceTheory.rules[46].premises[1] (List.getElem_mem ..) "DerivedBetter" (by decide +kernel)
    change tr.actionOccursAt ⟨"DerivedBetter",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"winner",.msg⟩),cls (σ ⟨"second",.msg⟩),cls (σ ⟨"reason_second",.msg⟩)]⟩ prior1 at better1
    rw [runEq,branchEq] at better1
    obtain ⟨prior2,better2,early2⟩ := fire.priorMirror sourceTheory.rules[46].premises[2] (List.getElem_mem ..) "DerivedBetter" (by decide +kernel)
    change tr.actionOccursAt ⟨"DerivedBetter",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"winner",.msg⟩),cls (σ ⟨"third",.msg⟩),cls (σ ⟨"reason_third",.msg⟩)]⟩ prior2 at better2
    rw [runEq,branchEq] at better2
    have apart := fire.distinctLabels sourceTheory.rules[46].premises[0] (List.getElem_mem ..) 3 4 lit_inj (by decide +kernel)
    refine ⟨(σ ⟨"second",.msg⟩), fire.sorted ⟨"second",.msg⟩, (σ ⟨"third",.msg⟩), fire.sorted ⟨"third",.msg⟩, (σ ⟨"reason_second",.msg⟩), fire.sorted ⟨"reason_second",.msg⟩, (σ ⟨"reason_third",.msg⟩), fire.sorted ⟨"reason_third",.msg⟩,prior1,prior2,better1,better2,early1,early2,?_⟩
    exact fun eq => apart (congrArg some (Msg.cls_eq_iff.mpr eq))
  · have runEq : cls (σ ⟨"run",.msg⟩) = cls run := (List.cons.inj args).1
    have branchEq : cls (σ ⟨"winner",.msg⟩) = cls branch := (List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1
    obtain ⟨prior1,better1,early1⟩ := fire.priorMirror sourceTheory.rules[47].premises[1] (List.getElem_mem ..) "DerivedBetter" (by decide +kernel)
    change tr.actionOccursAt ⟨"DerivedBetter",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"winner",.msg⟩),cls (σ ⟨"first",.msg⟩),cls (σ ⟨"reason_first",.msg⟩)]⟩ prior1 at better1
    rw [runEq,branchEq] at better1
    obtain ⟨prior2,better2,early2⟩ := fire.priorMirror sourceTheory.rules[47].premises[2] (List.getElem_mem ..) "DerivedBetter" (by decide +kernel)
    change tr.actionOccursAt ⟨"DerivedBetter",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"winner",.msg⟩),cls (σ ⟨"third",.msg⟩),cls (σ ⟨"reason_third",.msg⟩)]⟩ prior2 at better2
    rw [runEq,branchEq] at better2
    have apart := fire.distinctLabels sourceTheory.rules[47].premises[0] (List.getElem_mem ..) 2 4 lit_inj (by decide +kernel)
    refine ⟨(σ ⟨"first",.msg⟩), fire.sorted ⟨"first",.msg⟩, (σ ⟨"third",.msg⟩), fire.sorted ⟨"third",.msg⟩, (σ ⟨"reason_first",.msg⟩), fire.sorted ⟨"reason_first",.msg⟩, (σ ⟨"reason_third",.msg⟩), fire.sorted ⟨"reason_third",.msg⟩,prior1,prior2,better1,better2,early1,early2,?_⟩
    exact fun eq => apart (congrArg some (Msg.cls_eq_iff.mpr eq))
  · have runEq : cls (σ ⟨"run",.msg⟩) = cls run := (List.cons.inj args).1
    have branchEq : cls (σ ⟨"winner",.msg⟩) = cls branch := (List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1
    obtain ⟨prior1,better1,early1⟩ := fire.priorMirror sourceTheory.rules[48].premises[1] (List.getElem_mem ..) "DerivedBetter" (by decide +kernel)
    change tr.actionOccursAt ⟨"DerivedBetter",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"winner",.msg⟩),cls (σ ⟨"first",.msg⟩),cls (σ ⟨"reason_first",.msg⟩)]⟩ prior1 at better1
    rw [runEq,branchEq] at better1
    obtain ⟨prior2,better2,early2⟩ := fire.priorMirror sourceTheory.rules[48].premises[2] (List.getElem_mem ..) "DerivedBetter" (by decide +kernel)
    change tr.actionOccursAt ⟨"DerivedBetter",false,[cls (σ ⟨"run",.msg⟩),cls (σ ⟨"winner",.msg⟩),cls (σ ⟨"second",.msg⟩),cls (σ ⟨"reason_second",.msg⟩)]⟩ prior2 at better2
    rw [runEq,branchEq] at better2
    have apart := fire.distinctLabels sourceTheory.rules[48].premises[0] (List.getElem_mem ..) 2 3 lit_inj (by decide +kernel)
    refine ⟨(σ ⟨"first",.msg⟩), fire.sorted ⟨"first",.msg⟩, (σ ⟨"second",.msg⟩), fire.sorted ⟨"second",.msg⟩, (σ ⟨"reason_first",.msg⟩), fire.sorted ⟨"reason_first",.msg⟩, (σ ⟨"reason_second",.msg⟩), fire.sorted ⟨"reason_second",.msg⟩,prior1,prior2,better1,better2,early1,early2,?_⟩
    exact fun eq => apart (congrArg some (Msg.cls_eq_iff.mpr eq))

#tamarin_check_axioms proof
end distributed_convergence_v0.three_branch_selection_requires_dominance
