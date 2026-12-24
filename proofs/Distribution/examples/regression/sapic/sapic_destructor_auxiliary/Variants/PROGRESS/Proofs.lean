/- Proofs about `sapic-destructor-auxiliary.spthy` read with `-D=PROGRESS`
(`examples/regression/sapic/sapic-destructor-auxiliary+PROGRESS.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Variants.PROGRESS.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean SapicDestructorAuxiliary_PROGRESS.deep as SapicDestructorAuxiliary_PROGRESS.DyLean

namespace SapicDestructorAuxiliary_PROGRESS.DyLean
#tamarin_model_correspondence
end SapicDestructorAuxiliary_PROGRESS.DyLean

namespace SapicDestructorAuxiliary_PROGRESS
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- **`no_failure`** of the derived DyLean model. -/
theorem no_failure_model : DyLean.Holds no_failure.deep := by
  simp only [DyLean.Holds, DSL.Holds, no_failure.deep, AllTraces, Theory.formula, Formula.dsl]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp [updTime]
  intro n hact
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre, r, σ, hs, hstep, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep.mem
  simp only [deep, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Rule.model, Init.deep, letzdboxokhiddentag_1_.deep, letzdboxokhiddentag_3_.deep,
      letzdboxokhiddentag_5_.deep, eventSeenz_0_1.deep, letzdboxokhiddentag_2_.deep,
      letzdboxokhiddentag_4_.deep, letzdboxokhiddentag_6_.deep, Rule.factE] at hact; done)
  -- the premise `State_2(~prog_)`, stored before the step
  have hlen := hstep.checks.1
  simp [Rule.model, eventFailed_0_2.deep] at hlen
  obtain ⟨h0, rfl⟩ : ∃ h0, hs = [h0] := by
    match hs, hlen with | [h0], _ => exact ⟨h0, rfl⟩
  have hp := hstep.prem (_, h0) (by simp [Rule.model, eventFailed_0_2.deep]; rfl)
  simp [Rule.model, eventFailed_0_2.deep, Rule.premE, Prem.fact] at hp
  obtain ⟨-, hh0⟩ := hp
  obtain ⟨pre', r', σ', hs', c, hc, hstep', hf, -⟩ := fact_origin hes hh0
  have hm' := hstep'.mem
  simp only [deep, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (simp [Rule.model, Init.deep, letzdboxokhiddentag_1_.deep, letzdboxokhiddentag_3_.deep,
      letzdboxokhiddentag_5_.deep, eventSeenz_0_1.deep, letzdboxokhiddentag_2_.deep,
      letzdboxokhiddentag_4_.deep, letzdboxokhiddentag_6_.deep, eventFailed_0_2.deep,
      Rule.factE] at hmem; done)
  all_goals (have hev := hstep'.event)
  all_goals (have hres' := hres)
  all_goals (simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp] at hres')
  all_goals (obtain ⟨h2, h4, h6, -⟩ := hres')
  all_goals (simp (config := {decide := true}) [Theory.formula, Formula.dsl,
      Restr_letzdboxokhiddentag_2__1.deep,
    Restr_letzdboxokhiddentag_4__1.deep, Restr_letzdboxokhiddentag_6__1.deep, updTime, updEnv, Formula.nfVars,
    Term.nfVars, nfSym, Term.ev, Term.evs, DyLean.theoryData, deep, sig] at h2 h4 h6)
  all_goals (have hact' := (actionAt_build hd es _ _).2 ⟨_, hev,
      List.mem_map_of_mem (f := LAction.user) (List.mem_cons_self ..)⟩)
  · exact h2 _ hact' (pub "ok") (pub "hidden") rfl
  · exact h4 _ _ hact'
  · exact h6 _ _ hact'

/-- **`no_failure`**: the model's proof, carried over by `semantics_iff`. -/
theorem no_failure_proof : no_failure :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 no_failure_model

end SapicDestructorAuxiliary_PROGRESS
