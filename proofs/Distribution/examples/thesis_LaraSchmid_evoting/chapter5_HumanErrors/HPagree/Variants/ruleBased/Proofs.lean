/- Proofs about `HPagree.spthy` read with `-D=ruleBased`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+ruleBased.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.ruleBased.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean HPagree_ruleBased.deep as HPagree_ruleBased.DyLean

namespace HPagree_ruleBased.DyLean
#tamarin_model_correspondence
end HPagree_ruleBased.DyLean

namespace HPagree_ruleBased
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_Fresh.deep, H_Send_I.deep, H_Receive_I.deep, H_Send_S.deep, H_Receive_S.deep, H_Receive_A.deep,
      H_Claim.deep, ChanOut_S.deep, ChanIn_S.deep, ChanOut_A.deep, ChanIn_A.deep,
      publickeyinfrastructure.deep, Setup.deep, H_1.deep, P_1.deep, Rule.premE, Rule.factE, Prem.fact,
      Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- **`agree_HE`** of the derived DyLean model. -/
theorem agree_HE_model : DyLean.Holds agree_HE.deep := by
  simp only [DyLean.Holds, DSL.Holds, agree_HE.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.nfVars, nfSym, Term.ev, Term.evs,
      DyLean.theoryData]
  intro P m n hact
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  -- `Commit(P, 'H1', m)` is an action of `P_1` only
  obtain ⟨pre, r, σ, hs, hstep, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  unfold_rules at hact
  obtain ⟨rfl, hH, rfl⟩ := hact
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨h0, h1, rfl⟩ : ∃ h0 h1, hs = [h0, h1] := by
    match hs, hlen with | [h0, h1], _ => exact ⟨h0, h1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAgP⟩, hlt1, hIn⟩ := hp
  -- its premise `In_S(H1, P, <'m', m>)` is concluded by `ChanIn_S` only
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, hk1⟩ := fact_origin hes hIn
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨hA1, hB1, hx1⟩ := hmem
  -- the premise `!Sec(H1, P, <'m', m>)` of `ChanIn_S` is concluded by `ChanOut_S` only
  have hlen1 := hstep1.checks.1
  unfold_rules at hlen1
  obtain ⟨g0, rfl⟩ : ∃ g0, hs1 = [g0] := by
    match hs1, hlen1 with | [g0], _ => exact ⟨g0, rfl⟩
  have hp1 := hstep1.prem
  unfold_rules at hp1
  obtain ⟨hlt0, hSec⟩ := hp1
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hSec
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨hA2, hB2, hx2⟩ := hmem
  -- the premise `Out_S(H1, P, <'m', m>)` of `ChanOut_S` is concluded by `H_Send_S` and `H_1`
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g1, rfl⟩ : ∃ g1, hs2 = [g1] := by
    match hs2, hlen2 with | [g1], _ => exact ⟨g1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨hlt2, hOut⟩ := hp2
  obtain ⟨pre3, r3, σ3, hs3, c3, hc3, hstep3, hf3, hk3⟩ := fact_origin hes hOut
  have hm3 := hstep3.mem
  rule_cases hm3
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc3; rw [hf3] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` sends `<$t, x>` from its premise `!HK(H1, $t, x)`
    obtain ⟨hA3, hB3, hx3⟩ := hmem
    obtain ⟨ht3, hxx3⟩ := pair_inj (hx1.trans (hx2.trans hx3))
    have hlen3 := hstep3.checks.1
    unfold_rules at hlen3
    obtain ⟨g2, rfl⟩ : ∃ g2, hs3 = [g2] := by
      match hs3, hlen3 with | [g2], _ => exact ⟨g2, rfl⟩
    have hp3 := hstep3.prem
    unfold_rules at hp3
    obtain ⟨-, hHK⟩ := hp3
    -- every rule that concludes `!HK(a, b, c)` logs `HK_event(a, b, c)`
    obtain ⟨i5, hev5⟩ : ∃ i, ActionAt (build es) i
        (LAction.user (⟨"HK_event", false, [σ3 (⟨"H", .pub⟩ : Var), σ3 (⟨"t", .pub⟩ : Var), σ3 (⟨"x",
            .msg⟩ : Var)]⟩ : DFact)) := by
      obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hHK
      have hm5 := hstep5.mem
      rule_cases hm5
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      all_goals (refine ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep5.event, ?_⟩⟩)
      all_goals (simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Fresh.deep,
          H_Send_I.deep, H_Receive_I.deep, H_Send_S.deep, H_Receive_S.deep, H_Receive_A.deep, H_Claim.deep,
          ChanOut_S.deep, ChanIn_S.deep, ChanOut_A.deep, ChanIn_A.deep, publickeyinfrastructure.deep,
          Setup.deep, H_1.deep, P_1.deep, Rule.factE, Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hmem ⊢)
      all_goals exact hmem
    -- `AgSt_P(P, H1)` comes from `Setup`, which logs `NoOverwrite(H1, 'm')`, `HK_event(H1, 'm', ~m)` and the
    -- goal
    obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hAgP
    have hm4 := hstep4.mem
    rule_cases hm4
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
    all_goals try (unfold_rules at hmem; done)
    unfold_rules at hmem
    have hA4 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ4 hs4 pre4.length).actions,
        ActionAt (build es) (pre4.length + (Rule.model sig Setup.deep).nFresh) a :=
      fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep4.event, ha⟩
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA4
    have hres' := hres
    simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp] at hres'
    obtain ⟨-, hNO, hDC, -⟩ := hres'
    simp (config := {decide := true}) [Theory.formula, Formula.dsl, NoOverwrite.deep, DoClaimBeforeSend.deep,
      updTime, updEnv, Term.ev, Term.evs] at hNO hDC
    -- so the human's message is the one fixed in `Setup`, and `Setup` logs the goal
    obtain ⟨hP4, hH4⟩ := hmem
    obtain ⟨-, -, hGoal, -, hHK4, -, -, hNO4, hDC4⟩ := hA4
    have eH : pub "H1" = σ4 (⟨"H", .pub⟩ : Var) := hH.trans hH4
    have eH3 : σ3 (⟨"H", .pub⟩ : Var) = pub "H1" := (hH.trans (hA1.trans (hA2.trans hA3))).symm
    rw [← eH] at hNO4 hHK4 hGoal hDC4
    rw [eH3, ← ht3, ← hxx3] at hev5
    have em := hNO _ _ _ _ _ _ hNO4 hev5 hHK4
    have hsig : deep.sig = sig := rfl
    rw [hsig, em, hP4]
    -- `H_Send_S` logs `Send(H1, P, <'m', m>)`, so `DoClaimBeforeSend` gives a claim before it
    have hSend : ActionAt (build es) (pre3.length + (Rule.model sig H_Send_S.deep).nFresh)
        (LAction.user (⟨"Send", false, [σ3 (⟨"H", .pub⟩ : Var), σ3 (⟨"A", .pub⟩ : Var),
          appN sig "pair" [σ3 (⟨"t", .pub⟩ : Var), σ3 (⟨"x", .msg⟩ : Var)]]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [eH3, ← ht3, ← hxx3] at hSend
    obtain ⟨j, hj, hjlt⟩ := hDC _ _ _ _ _ hDC4 hSend
    exact ⟨⟨_, hGoal⟩, j, hj, by omega⟩
  · -- `H_1` logs `Infallible(H1)`, which the restriction `DistinguishedHuman_RuleBased` excludes
    have hI : ActionAt (build es) _ (LAction.user (⟨"Infallible", false, [σ3 (⟨"H",
        .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_1.deep, Rule.factE, Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    have hres' := hres
    simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp] at hres'
    obtain ⟨hRB, -⟩ := hres'
    simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_RuleBased.deep,
        updTime,
      updEnv, Term.ev, Term.evs] at hRB
    exact (hRB _ _ hI).elim

/-- **`agree_HE`**: the model's proof, carried over by `semantics_iff`. -/
theorem agree_HE_proof : agree_HE :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 agree_HE_model

/-- **`agree_HE2`** of the derived DyLean model. -/
theorem agree_HE2_model : DyLean.Holds agree_HE2.deep := by
  simp only [DyLean.Holds, DSL.Holds, agree_HE2.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.nfVars, nfSym, Term.ev, Term.evs,
      DyLean.theoryData]
  intro P m n hact
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  -- `Commit(P, 'H1', m)` is an action of `P_1` only
  obtain ⟨pre, r, σ, hs, hstep, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  unfold_rules at hact
  obtain ⟨rfl, hH, rfl⟩ := hact
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨h0, h1, rfl⟩ : ∃ h0 h1, hs = [h0, h1] := by
    match hs, hlen with | [h0, h1], _ => exact ⟨h0, h1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAgP⟩, -, hIn⟩ := hp
  -- its premise `In_S(H1, P, <'m', m>)` is concluded by `ChanIn_S` only
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes hIn
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨hA1, hB1, hx1⟩ := hmem
  -- the premise `!Sec(H1, P, <'m', m>)` of `ChanIn_S` is concluded by `ChanOut_S` only
  have hlen1 := hstep1.checks.1
  unfold_rules at hlen1
  obtain ⟨g0, rfl⟩ : ∃ g0, hs1 = [g0] := by
    match hs1, hlen1 with | [g0], _ => exact ⟨g0, rfl⟩
  have hp1 := hstep1.prem
  unfold_rules at hp1
  obtain ⟨-, hSec⟩ := hp1
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hSec
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨hA2, hB2, hx2⟩ := hmem
  -- the premise `Out_S(H1, P, <'m', m>)` of `ChanOut_S` is concluded by `H_Send_S` and `H_1`
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g1, rfl⟩ : ∃ g1, hs2 = [g1] := by
    match hs2, hlen2 with | [g1], _ => exact ⟨g1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨-, hOut⟩ := hp2
  obtain ⟨pre3, r3, σ3, hs3, c3, hc3, hstep3, hf3, -⟩ := fact_origin hes hOut
  have hm3 := hstep3.mem
  rule_cases hm3
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc3; rw [hf3] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` sends `<$t, x>` from its premise `!HK(H1, $t, x)`
    obtain ⟨hA3, hB3, hx3⟩ := hmem
    obtain ⟨ht3, hxx3⟩ := pair_inj (hx1.trans (hx2.trans hx3))
    have hlen3 := hstep3.checks.1
    unfold_rules at hlen3
    obtain ⟨g2, rfl⟩ : ∃ g2, hs3 = [g2] := by
      match hs3, hlen3 with | [g2], _ => exact ⟨g2, rfl⟩
    have hp3 := hstep3.prem
    unfold_rules at hp3
    obtain ⟨-, hHK⟩ := hp3
    -- every rule that concludes `!HK(a, b, c)` logs `HK_event(a, b, c)`
    obtain ⟨i5, hev5⟩ : ∃ i, ActionAt (build es) i
        (LAction.user (⟨"HK_event", false, [σ3 (⟨"H", .pub⟩ : Var), σ3 (⟨"t", .pub⟩ : Var), σ3 (⟨"x",
            .msg⟩ : Var)]⟩ : DFact)) := by
      obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hHK
      have hm5 := hstep5.mem
      rule_cases hm5
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      all_goals (refine ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep5.event, ?_⟩⟩)
      all_goals (simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Fresh.deep,
          H_Send_I.deep, H_Receive_I.deep, H_Send_S.deep, H_Receive_S.deep, H_Receive_A.deep, H_Claim.deep,
          ChanOut_S.deep, ChanIn_S.deep, ChanOut_A.deep, ChanIn_A.deep, publickeyinfrastructure.deep,
          Setup.deep, H_1.deep, P_1.deep, Rule.factE, Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hmem ⊢)
      all_goals exact hmem
    -- `AgSt_P(P, H1)` comes from `Setup`, which logs `NoOverwrite(H1, 'm')`, `HK_event(H1, 'm', ~m)` and the
    -- goal
    obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hAgP
    have hm4 := hstep4.mem
    rule_cases hm4
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
    all_goals try (unfold_rules at hmem; done)
    unfold_rules at hmem
    have hA4 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ4 hs4 pre4.length).actions,
        ActionAt (build es) (pre4.length + (Rule.model sig Setup.deep).nFresh) a :=
      fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep4.event, ha⟩
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA4
    have hres' := hres
    simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp] at hres'
    obtain ⟨-, hNO, -⟩ := hres'
    simp (config := {decide := true}) [Theory.formula, Formula.dsl, NoOverwrite.deep, updTime,
      updEnv, Term.ev, Term.evs] at hNO
    -- so the human's message is the one fixed in `Setup`, and `Setup` logs the goal
    obtain ⟨hP4, hH4⟩ := hmem
    obtain ⟨-, -, hGoal, -, hHK4, -, -, hNO4, -⟩ := hA4
    have eH : pub "H1" = σ4 (⟨"H", .pub⟩ : Var) := hH.trans hH4
    have eH3 : σ3 (⟨"H", .pub⟩ : Var) = pub "H1" := (hH.trans (hA1.trans (hA2.trans hA3))).symm
    rw [← eH] at hNO4 hHK4 hGoal
    rw [eH3, ← ht3, ← hxx3] at hev5
    have em := hNO _ _ _ _ _ _ hNO4 hev5 hHK4
    have hsig : deep.sig = sig := rfl
    rw [hsig, em, hP4]
    exact ⟨_, hGoal⟩
  · -- `H_1` logs `Infallible(H1)`, which the restriction `DistinguishedHuman_RuleBased` excludes
    have hI : ActionAt (build es) _ (LAction.user (⟨"Infallible", false, [σ3 (⟨"H",
        .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_1.deep, Rule.factE, Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    have hres' := hres
    simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp] at hres'
    obtain ⟨hRB, -⟩ := hres'
    simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_RuleBased.deep,
        updTime,
      updEnv, Term.ev, Term.evs] at hRB
    exact (hRB _ _ hI).elim

/-- **`agree_HE2`**: the model's proof, carried over by `semantics_iff`. -/
theorem agree_HE2_proof : agree_HE2 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 agree_HE2_model

end HPagree_ruleBased
