/- Proofs about `sapic-lookup-destructor-progress.spthy` read with `-D=NESTED`
(`examples/regression/trace/sapic-lookup-destructor-progress+NESTED.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Variants.NESTED.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean SapicLookupDestructorProgress_NESTED.deep as SapicLookupDestructorProgress_NESTED.DyLean

namespace SapicLookupDestructorProgress_NESTED.DyLean
#tamarin_model_correspondence
end SapicLookupDestructorProgress_NESTED.DyLean

namespace SapicLookupDestructorProgress_NESTED
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      Init.deep, insertcellvalue_0_.deep, lookupcellasv_0_1.deep, letabunboxboxunboxboxvv_1_11.deep,
      letabunboxboxunboxboxvv_3_11.deep, letabunboxboxunboxboxvv_5_11.deep,
      letabunboxboxunboxboxvv_7_11.deep, eventSeenab_0_111.deep, letabunboxboxunboxboxvv_2_11.deep,
      letabunboxboxunboxboxvv_4_11.deep, letabunboxboxunboxboxvv_6_11.deep,
      letabunboxboxunboxboxvv_8_11.deep, lookupcellasv_1_1.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- `box` is a free symbol of the theory. -/
theorem box_inj {a b : Bytes} (h : appN sig "box" [a] = appN sig "box" [b]) : a = b := by
  rw [appN_of_freeSymN sig (f := "box") (by decide), appN_of_freeSymN sig (f := "box") (by decide)] at h
  simpa using (node_inj h).2

/-- **`value_preserved`** of the derived DyLean model. -/
theorem value_preserved_model : DyLean.Holds value_preserved.deep := by
  simp only [DyLean.Holds, DSL.Holds, value_preserved.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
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
  have hlen3 := hstep3.checks.1
  unfold_rules at hlen3
  obtain ⟨g3, rfl⟩ : ∃ g, hs3 = [g] := by match hs3, hlen3 with | [g], _ => exact ⟨g, rfl⟩
  have hp3 := hstep3.prem
  unfold_rules at hp3
  obtain ⟨-, hF3⟩ := hp3
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hF3
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨e4, -⟩ := hmem
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4, rfl⟩ : ∃ g, hs4 = [g] := by match hs4, hlen4 with | [g], _ => exact ⟨g, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hF4⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hF4
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨e5, -⟩ := hmem
  -- so `a` and `b` are the value `v` that the lookup read: `box` and `pair` are free
  obtain ⟨x1, y1⟩ := pair_inj e2
  obtain ⟨x2, y2⟩ := pair_inj ((box_inj e3).trans e4)
  obtain ⟨x3, y3⟩ := pair_inj (box_inj e5)
  -- the lookup logs `IsIn('cell', v)`; by `set_in`, `Insert('cell', v)` was logged before, by
  -- `insertcellvalue_0_` only, so `v = 'value'`
  have hv : σ5 (⟨"v.1", .msg⟩ : Var) = pub "value" := by
    have hIsIn : ActionAt (build es) _ (LAction.user (⟨"IsIn", false, [pub "cell", σ5 (⟨"v.1",
        .msg⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep5.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, lookupcellasv_0_1.deep,
          Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    have hres' := hres
    simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp] at hres'
    obtain ⟨-, -, -, -, hset, -⟩ := hres'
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
  exact ⟨ea.trans (x1.trans (x2.trans (x3.trans hv))), eb.trans (y1.trans (y2.trans (y3.trans hv)))⟩

/-- **`value_preserved`**: the model's proof, carried over by `semantics_iff`. -/
theorem value_preserved_proof : value_preserved :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 value_preserved_model

end SapicLookupDestructorProgress_NESTED
