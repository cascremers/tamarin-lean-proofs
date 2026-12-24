/- Proofs about `sapic-let-macros.spthy` read with `-D=PROGRESS`
(`examples/regression/sapic/sapic-let-macros+PROGRESS.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.regression.sapic.sapic_let_macros.Variants.PROGRESS.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean SapicLetMacros_PROGRESS.deep as SapicLetMacros_PROGRESS.DyLean

namespace SapicLetMacros_PROGRESS.DyLean
#tamarin_model_correspondence
end SapicLetMacros_PROGRESS.DyLean

namespace SapicLetMacros_PROGRESS
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      eventResultrootoktagoktag_0_11111111111.deep, eventResultnestedoktagtailoktagtail_0_11111111121.deep,
      letytagoktag_1_1111111121.deep, eventResultpatternyok_0_11111111211.deep,
      letytagoktag_2_1111111121.deep, eventWrong_0_11111111212.deep, PatternMacro_0_11111112.deep,
      letytagoktag_1_111111121.deep, eventResultpatternmacroyok_0_1111111211.deep,
      letytagoktag_2_111111121.deep, eventWrong_0_1111111212.deep, Composed_0_1111112.deep,
      Evaluation_0_111112.deep, letydcdcok_1_1111121.deep, letydcdcok_3_1111121.deep,
      letydcdcok_5_1111121.deep, letydcdcok_7_1111121.deep, eventResultevaluationyok_0_11111211.deep,
      letydcdcok_2_1111121.deep, letydcdcok_4_1111121.deep, letydcdcok_6_1111121.deep,
      letydcdcok_8_1111121.deep, eventWrong_0_11111212.deep, Argument_0_11112.deep,
      letydcoktag_1_111121.deep, letydcoktag_3_111121.deep, eventResultargumentyoktag_0_1111211.deep,
      letydcoktag_2_111121.deep, letydcoktag_4_111121.deep, eventWrong_0_1111212.deep, Discarded_0_1112.deep,
      Failing_0_112.deep, letydbadtag_1_1121.deep, letydbadtag_3_1121.deep, letydbadtag_5_1121.deep,
      eventWrong_0_11211.deep, letydbadtag_2_1121.deep, letydbadtag_4_1121.deep, letydbadtag_6_1121.deep,
      eventFaileddestructor_0_11212.deep, Undefined_0_12.deep, Init.deep, Typed_0_2.deep,
      inxbitstring_0_21.deep, eventResulttypedxbitstringtagxbitstringtag_0_211.deep, Rule.premE, Rule.factE,
      Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?,
      List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- `c` is a free symbol of the theory. -/
theorem c_inj {a b : Bytes} (h : appN sig "c" [a] = appN sig "c" [b]) : a = b := by
  rw [appN_of_freeSymN sig (f := "c") (by decide), appN_of_freeSymN sig (f := "c") (by decide)] at h
  simpa using (node_inj h).2

/-- A public constant is not an application of `c`. -/
theorem c_ne_pub (a : Bytes) (s : String) : appN sig "c" [a] ≠ pub s := by
  rw [appN_of_freeSymN sig (f := "c") (by decide)]
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp only [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_node] at this
  cases this

/-- **`no_wrong`** of the derived DyLean model. -/
theorem no_wrong_model : DyLean.Holds no_wrong.deep := by
  simp only [DyLean.Holds, DSL.Holds, no_wrong.deep, AllTraces, Theory.formula, Formula.dsl]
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
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  -- five rules log `Wrong()`, each from one state fact
  all_goals (have hlen := hstep.checks.1; unfold_rules at hlen)
  all_goals (obtain ⟨h0, rfl⟩ : ∃ h0, hs = [h0] := by match hs, hlen with | [h0], _ => exact ⟨h0, rfl⟩)
  all_goals (have hp := hstep.prem; unfold_rules at hp; obtain ⟨-, hh0⟩ := hp)
  all_goals (obtain ⟨pre', r', σ', hs', c, hc, hstep', hf, -⟩ := fact_origin hes hh0)
  all_goals (have hm' := hstep'.mem; rule_cases hm')
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  -- most of the rules that conclude these state facts log an action that a restriction excludes
  all_goals (have hres' := hres; simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp] at hres'; obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8,
        -⟩ := hres')
  all_goals (simp (config := {decide := true}) [Theory.formula, Formula.dsl,
      Restr_letytagoktag_2_1111111121_1.deep, Restr_letytagoktag_2_111111121_1.deep,
      Restr_letydcdcok_2_1111121_1.deep, Restr_letydcdcok_4_1111121_1.deep,
      Restr_letydcdcok_6_1111121_1.deep, Restr_letydcdcok_8_1111121_1.deep,
      Restr_letydcoktag_2_111121_1.deep, Restr_letydcoktag_4_111121_1.deep,
    updTime, updEnv, Term.ev] at r1 r2 r3 r4 r5 r6 r7 r8)
  all_goals try (have hact' := (actionAt_build hd es _ _).2 ⟨_, hstep'.event,
    List.mem_map_of_mem (f := LAction.user) (List.mem_cons_self ..)⟩)
  · exact r1 _ hact' (pub "ok") rfl
  · exact r2 _ hact' (pub "ok") rfl
  · exact r3 _ hact' (pub "ok") rfl
  · exact r4 _ _ hact'
  · exact r5 _ _ hact' _ rfl
  · exact r6 _ _ hact'
  · exact r7 _ hact' (appN sig "pair" [pub "ok", pub "tag"]) rfl
  · exact r8 _ _ hact'
  -- the state `State_11211` of `let y.9 = <d('bad'), 'tag'>`: its chain of `let` facts begins with
  -- `Let_11211(c(x), ~prog_)`, which only `Failing_0_112` concludes, as `Let_11211('bad', ~prog_)`
  have hlen1 := hstep'.checks.1
  unfold_rules at hlen1
  obtain ⟨g1, rfl⟩ : ∃ g, hs' = [g] := by match hs', hlen1 with | [g], _ => exact ⟨g, rfl⟩
  have hp1 := hstep'.prem
  unfold_rules at hp1
  obtain ⟨-, hF1⟩ := hp1
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hF1
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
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
  exact c_ne_pub _ "bad" hmem.1

/-- **`no_wrong`**: the model's proof, carried over by `semantics_iff`. -/
theorem no_wrong_proof : no_wrong :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 no_wrong_model

/-- **`values`** of the derived DyLean model. -/
theorem values_model : DyLean.Holds values.deep := by
  simp only [DyLean.Holds, DSL.Holds, values.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro label y expected n hact
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre0, r0, σ0, hs0, hstep0, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep0.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals (unfold_rules at hact; obtain ⟨-, rfl, rfl⟩ := hact)
  -- `Result(label, y, expected)` with the same term twice
  all_goals try rfl
  · -- `pattern`: `y` is matched in `<y, 'tag'>` against `Init`'s `<'ok', 'tag'>`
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
    obtain ⟨-, e1⟩ := hmem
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
    exact e1.trans (pair_inj e2).1
  · -- `pattern_macro`: the same, against `PatternMacro_0_11111112`'s `<'ok', 'tag'>`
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
    obtain ⟨-, e1⟩ := hmem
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
    exact e1.trans (pair_inj e2).1
  · -- `evaluation`: `d(c(d(c('ok'))))` evaluates to `'ok'` along the `let` facts; `c` is free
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
    obtain ⟨-, e1⟩ := hmem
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
    exact e1.trans (e2.trans ((c_inj e3).trans (e4.trans (c_inj e5))))
  · -- `argument`: `d(c(<'ok', 'tag'>))` evaluates to `<'ok', 'tag'>`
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
    obtain ⟨-, e1⟩ := hmem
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
    exact e1.trans (e2.trans (c_inj e3))

/-- **`values`**: the model's proof, carried over by `semantics_iff`. -/
theorem values_proof : values :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 values_model

end SapicLetMacros_PROGRESS
