/- The extra Unbound rule only outputs a message. The origin of Seen still
   runs through the two let steps and a lookup constrained by set_in. -/
import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Variants.UNBOUND.ReplayModel
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

namespace SapicLookupDestructorProgress_UNBOUND.Replay
#tamarin_model_correspondence
end SapicLookupDestructorProgress_UNBOUND.Replay

namespace SapicLookupDestructorProgress_UNBOUND
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      Unbound.deep, Init.deep, insertcellvalue_0_.deep, lookupcellasv_0_1.deep, letabunboxboxvv_1_11.deep,
      letabunboxboxvv_3_11.deep, eventSeenab_0_111.deep, letabunboxboxvv_2_11.deep,
      letabunboxboxvv_4_11.deep, lookupcellasv_1_1.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- `box` is a free symbol of the theory. -/
theorem box_inj {a b : Bytes} (h : appN sig "box" [a] = appN sig "box" [b]) : a = b := by
  rw [appN_of_freeSymN sig (f := "box") (by decide), appN_of_freeSymN sig (f := "box") (by decide)] at h
  simpa using (node_inj h).2

/-- **`value_preserved`** of the derived DyLean model. -/
theorem value_preserved_model : Replay.Holds value_preserved.deep := by
  simp only [Replay.Holds, DSL.Holds, value_preserved.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [Replay.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := Replay.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Replay.theoryData]
  intro a b n hact
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre0, r0, σ0, hs0, hstep0, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep0.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  unfold_rules at hact
  obtain ⟨rfl, rfl⟩ := hact
  have hlen0 := hstep0.checks.1
  unfold_rules at hlen0
  obtain ⟨g0, rfl⟩ : ∃ g, hs0 = [g] := by match hs0, hlen0 with | [g], _ => exact ⟨g, rfl⟩
  have hp0 := hstep0.prem
  unfold_rules at hp0
  obtain ⟨-, hF0⟩ := hp0
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes hF0
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨-, ea, eb, -⟩ := hmem
  have hlen1 := hstep1.checks.1
  unfold_rules at hlen1
  obtain ⟨g1, rfl⟩ : ∃ g, hs1 = [g] := by match hs1, hlen1 with | [g], _ => exact ⟨g, rfl⟩
  have hp1 := hstep1.prem
  unfold_rules at hp1
  obtain ⟨-, hF1⟩ := hp1
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hF1
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨e2, -⟩ := hmem
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2, rfl⟩ : ∃ g, hs2 = [g] := by match hs2, hlen2 with | [g], _ => exact ⟨g, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨-, hF2⟩ := hp2
  obtain ⟨pre3, r3, σ3, hs3, c3, hc3, hstep3, hf3, -⟩ := fact_origin hes hF2
  have hm3 := hstep3.mem
  rule_cases hm3
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc3; rw [hf3] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨e3, -⟩ := hmem
  -- so `a` and `b` are the value `v` that the lookup read: `box` and `pair` are free
  obtain ⟨x1, y1⟩ := pair_inj e2
  obtain ⟨x3, y3⟩ := pair_inj (box_inj e3)
  -- the lookup logs `IsIn('cell', v)`; by `set_in`, `Insert('cell', v)` was logged before, by
  -- `insertcellvalue_0_` only, so `v = 'value'`
  have hv : σ3 (⟨"v.1", .msg⟩ : Var) = pub "value" := by
    have hIsIn : ActionAt (build es) _ (LAction.user (⟨"IsIn", false, [pub "cell", σ3 (⟨"v.1",
        .msg⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, lookupcellasv_0_1.deep,
          Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    have hres' := hres
    simp only [Theory.restrictionsHold, Replay.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp] at hres'
    obtain ⟨-, -, hset, -⟩ := hres'
    simp (config := {decide := true}) [Theory.formula, Formula.dsl, set_in.deep, updTime, updEnv,
        Term.ev] at hset
    obtain ⟨t2, ⟨hIns, -⟩, -⟩ := hset _ _ _ hIsIn
    rw [actionAt_build hd] at hIns
    obtain ⟨ri6, hri6, ha6⟩ := hIns
    obtain ⟨pre6, r6, σ6, hs6, hstep6, -, -, hact6⟩ := user_action_origin hes hri6 ha6
    have hm6 := hstep6.mem
    rule_cases hm6
    all_goals try (unfold_rules at hact6; done)
    unfold_rules at hact6
    exact hact6
  exact ⟨ea.trans (x1.trans (x3.trans hv)), eb.trans (y1.trans (y3.trans hv))⟩

/-- **`value_preserved`**: the model's proof, carried over by `semantics_iff`. -/
theorem value_preserved_proof : value_preserved :=
  (Replay.semantics_iff _ (by simp [Replay.theoryData, deep]) (by decide +kernel)).2 value_preserved_model

end SapicLookupDestructorProgress_UNBOUND
