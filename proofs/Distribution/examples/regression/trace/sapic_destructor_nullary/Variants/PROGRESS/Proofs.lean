/- Proofs about `sapic-destructor-nullary.spthy` read with `-D=PROGRESS`
(`examples/regression/trace/sapic-destructor-nullary+PROGRESS.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.regression.trace.sapic_destructor_nullary.Variants.PROGRESS.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean SapicDestructorNullary_PROGRESS.deep as SapicDestructorNullary_PROGRESS.DyLean

namespace SapicDestructorNullary_PROGRESS.DyLean
#tamarin_model_correspondence
end SapicDestructorNullary_PROGRESS.DyLean

namespace SapicDestructorNullary_PROGRESS
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      letyd_1_111.deep, letyd_3_111.deep, eventSeeny_0_1111.deep, letyd_2_111.deep, letyd_4_111.deep,
      eventWrong_0_1112.deep, letycd_0_112.deep, letycd_1_112.deep, letycd_3_112.deep, letycd_5_112.deep,
      eventNestedy_0_1121.deep, letycd_2_112.deep, letycd_4_112.deep, letycd_6_112.deep,
      eventWrong_0_1122.deep, eventMissing_0_12.deep, Init.deep, letad_0_2.deep, letad_1_2.deep,
      letad_3_2.deep, eventWrong_0_21.deep, letad_2_2.deep, letad_4_2.deep, eventMismatch_0_22.deep,
      Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?,
      List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

theorem ok_ne_pub (s : String) : appN sig "ok" [] ≠ pub s := by
  rw [appN_of_freeSymN sig (f := "ok") (by decide)]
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
  -- `Wrong()` is logged by `eventWrong_0_1112`, `eventWrong_0_1122` and `eventWrong_0_21`, from one state
  -- fact
  all_goals (have hlen := hstep.checks.1; unfold_rules at hlen)
  all_goals (obtain ⟨h0, rfl⟩ : ∃ h0, hs = [h0] := by match hs, hlen with | [h0], _ => exact ⟨h0, rfl⟩)
  all_goals (have hp := hstep.prem; unfold_rules at hp; obtain ⟨-, hh0⟩ := hp)
  all_goals (obtain ⟨pre', r', σ', hs', c, hc, hstep', hf, -⟩ := fact_origin hes hh0)
  all_goals (have hm' := hstep'.mem; rule_cases hm')
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  -- `State_1112` and `State_1122` come from rules whose actions the restrictions exclude
  all_goals (have hres' := hres; simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp] at hres'; obtain ⟨r1, r2, r3, r4, r5, -⟩ := hres')
  all_goals (simp (config := {decide := true}) [Theory.formula, Formula.dsl, Restr_letyd_2_111_1.deep,
    Restr_letyd_4_111_1.deep, Restr_letycd_2_112_1.deep, Restr_letycd_4_112_1.deep, Restr_letycd_6_112_1.deep,
    updTime, updEnv, Term.ev] at r1 r2 r3 r4 r5)
  all_goals try (
    have hact' := (actionAt_build hd es _ _).2 ⟨_, hstep'.event,
      List.mem_map_of_mem (f := LAction.user) (List.mem_cons_self ..)⟩
    first
      | exact r1 _ hact' | exact r2 _ _ hact' | exact r3 _ hact' | exact r4 _ _ hact'
      | exact r5 _ _ hact')
  -- `State_21` comes from `letad_3_2`, whose premise `Let_201('a', ~prog_)` only `letad_1_2` concludes,
  -- as `Let_201(ok, ~prog_)`; and `ok` is not `'a'`
  have hlen' := hstep'.checks.1
  unfold_rules at hlen'
  obtain ⟨g0, rfl⟩ : ∃ g0, hs' = [g0] := by match hs', hlen' with | [g0], _ => exact ⟨g0, rfl⟩
  have hp' := hstep'.prem
  unfold_rules at hp'
  obtain ⟨-, hg0⟩ := hp'
  obtain ⟨pre'', r'', σ'', hs'', c', hc', hstep'', hf', -⟩ := fact_origin hes hg0
  have hm'' := hstep''.mem
  rule_cases hm''
  all_goals (have hmem' : _ ∈ _ := List.getElem_mem hc'; rw [hf'] at hmem')
  all_goals try (unfold_rules at hmem'; done)
  unfold_rules at hmem'
  exact ok_ne_pub "a" hmem'.1.symm

/-- **`no_wrong`**: the model's proof, carried over by `semantics_iff`. -/
theorem no_wrong_proof : no_wrong :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 no_wrong_model

end SapicDestructorNullary_PROGRESS
