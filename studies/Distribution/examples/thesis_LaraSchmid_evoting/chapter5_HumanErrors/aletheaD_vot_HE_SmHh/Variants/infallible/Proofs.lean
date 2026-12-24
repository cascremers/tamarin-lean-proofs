/- Proofs about `aletheaD_vot_HE_SmHh.spthy` read with `-D=infallible`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh+infallible.spthy`,
design decision D414).

The flag `infallible` adds only restrictions: the configuration has the rules and the signature of
the file, and it admits only traces that the file admits. So an all-traces lemma that holds of the
file holds here too (`Tamarin.Semantics.Holds.of_restrictions_sublist`). Each proof takes the file's
theorem in Tamarin's semantics (`Generated.SemanticResults`), and Lean checks that the rules and the
signature are the file's (`rfl`), that the file's restrictions are among the configuration's, in
their order (`restrictions_sublist`), and that the lemma is an all-traces lemma (`rfl`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.Variants.infallible.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhBallotProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhTallProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhProofs
import Tamarin.Proofs.Restrictions
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

namespace aletheaD_vot_HE_SmHh_infallible

/-- **`EligVerif`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhBallotProofs.lean`). -/
theorem EligVerif_of_file : EligVerif :=
  aletheaD_vot_HE_SmHh.EligVerif.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`Tall_As_Rec_D`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhTallProofs.lean`). -/
theorem Tall_As_Rec_D_of_file : Tall_As_Rec_D :=
  aletheaD_vot_HE_SmHh.Tall_As_Rec_D.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`ballotsFromVoters_HE`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhBallotProofs.lean`). -/
theorem ballotsFromVoters_HE_of_file : ballotsFromVoters_HE :=
  aletheaD_vot_HE_SmHh.ballotsFromVoters_HE.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce1`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhProofs.lean`). -/
theorem onlyonce1_of_file : onlyonce1 :=
  aletheaD_vot_HE_SmHh.onlyonce1.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce2`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhProofs.lean`). -/
theorem onlyonce2_of_file : onlyonce2 :=
  aletheaD_vot_HE_SmHh.onlyonce2.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce3`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhProofs.lean`). -/
theorem onlyonce3_of_file : onlyonce3 :=
  aletheaD_vot_HE_SmHh.onlyonce3.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce4`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhProofs.lean`). -/
theorem onlyonce4_of_file : onlyonce4 :=
  aletheaD_vot_HE_SmHh.onlyonce4.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce6`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhProofs.lean`). -/
theorem onlyonce6_of_file : onlyonce6 :=
  aletheaD_vot_HE_SmHh.onlyonce6.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce7`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhProofs.lean`). -/
theorem onlyonce7_of_file : onlyonce7 :=
  aletheaD_vot_HE_SmHh.onlyonce7.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`secretSskD`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh/ThAletheaDVotHESmHhBallotProofs.lean`). -/
theorem secretSskD_of_file : secretSskD :=
  aletheaD_vot_HE_SmHh.secretSskD.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end aletheaD_vot_HE_SmHh_infallible

#tamarin_dylean aletheaD_vot_HE_SmHh_infallible.deep as aletheaD_vot_HE_SmHh_infallible.DyLean

namespace aletheaD_vot_HE_SmHh_infallible.DyLean
#tamarin_model_correspondence
end aletheaD_vot_HE_SmHh_infallible.DyLean

namespace aletheaD_vot_HE_SmHh_infallible
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_Fresh.deep, H_Send_I.deep, H_Receive_I.deep, H_Send_S.deep, H_Receive_S.deep,
      H_Receive_A.deep, H_Claim.deep, ChanOut_S.deep, ChanIn_S.deep, ChanOut_A.deep, ChanIn_A.deep,
      publickeyinfrastructure.deep, Setup.deep, H_1.deep, D_1.deep, H_2.deep, BB.deep, A_1.deep,
      H_3.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars,
      List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- Public constants are equal only if their names are. -/
@[simp] theorem pub_eq_iff {s t : String} : pub s = pub t ↔ s = t := ⟨pub_inj, fun h => h ▸ rfl⟩

/-- Applications of free symbols are equal only if the symbols and the arguments are. -/
@[simp] theorem free_eq_iff {f g : String} {xs ys : List Bytes} (hf : freeSymN sig f = true)
    (hg : freeSymN sig g = true) : appN sig f xs = appN sig g ys ↔ f = g ∧ xs = ys := by
  rw [appN_of_freeSymN sig hf, appN_of_freeSymN sig hg]
  exact ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- An application of a free symbol is not a public constant. -/
@[simp] theorem free_ne_pub {f s : String} {xs : List Bytes} (hf : freeSymN sig f = true) :
    appN sig f xs = pub s ↔ False := by
  rw [appN_of_freeSymN sig hf, iff_false]
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp only [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_node] at this
  cases this

/-- A public constant is not an application of a free symbol. -/
@[simp] theorem pub_ne_free {f s : String} {xs : List Bytes} (hf : freeSymN sig f = true) :
    pub s = appN sig f xs ↔ False :=
  ⟨fun h => (free_ne_pub hf).1 h.symm, False.elim⟩

/-- **`indivVerif_HE2`** of the derived DyLean model. -/
theorem indivVerif_HE2_model : DyLean.Holds indivVerif_HE2.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE2.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, hUHS, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, UntrainedHumanSetup.deep, updTime, updEnv, Term.ev] at hInf hOne hUHS
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n n' hact hGoal
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  -- `Claim('H1', 'IVHE2')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  obtain ⟨pre3, r3, σ3, hs3, hstep3, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · -- `H_Claim` logs `Untrained('H1')`
    have hU : ActionAt (build es) _ (LAction.user (⟨"Untrained", false, [σ3 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Claim.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- `H_3` reads `AgSt_H2('H1', <D, BB, v, b>)` and `In_A(BB, <'bs', b>)`
  have hlen3 := hstep3.checks.1
  unfold_rules at hlen3
  obtain ⟨g3_0, g3_1, rfl⟩ : ∃ g3_0 g3_1, hs3 = [g3_0, g3_1] := by
    match hs3, hlen3 with | [g3_0, g3_1], _ => exact ⟨g3_0, g3_1, rfl⟩
  have hp3 := hstep3.prem
  unfold_rules at hp3
  obtain ⟨⟨-, hAg⟩, -, hInA⟩ := hp3
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hInA
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA4, ex4⟩ := hmem
  -- `In_A` comes from `!Auth`, from `Out_A`, which `BB` concludes with `BB_rec` (`Setup` has another tag)
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
    match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hAuth⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hAuth
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA5, ex5⟩ := hmem
  have hlen5 := hstep5.checks.1
  unfold_rules at hlen5
  obtain ⟨g5_0, rfl⟩ : ∃ g5_0, hs5 = [g5_0] := by
    match hs5, hlen5 with | [g5_0], _ => exact ⟨g5_0, rfl⟩
  have hp5 := hstep5.prem
  unfold_rules at hp5
  obtain ⟨-, hOutA⟩ := hp5
  rw [← ex5, ← ex4] at hOutA
  obtain ⟨pre6, r6, σ6, hs6, c6, hc6, hstep6, hf6, -⟩ := fact_origin hes hOutA
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc6; rw [hf6] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eb6⟩ := hmem
  have hA6 : ∀ a ∈ ((Rule.model sig BB.deep).instAt σ6 hs6 pre6.length).actions,
      ActionAt (build es) (pre6.length + (Rule.model sig BB.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep6.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, BB.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA6
  obtain ⟨-, hRec, -⟩ := hA6
  rw [← eb6] at hRec
  -- `AgSt_H2` comes from `H_2`, which read the ballot from `In_S(D, 'H1', <'b', b>)`, and `AgSt_H1`
  obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hAg
  have hm7 := hstep7.mem
  rule_cases hm7
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, eb7⟩ := hmem
  have hlen7 := hstep7.checks.1
  unfold_rules at hlen7
  obtain ⟨g7_0, g7_1, rfl⟩ : ∃ g7_0 g7_1, hs7 = [g7_0, g7_1] := by
    match hs7, hlen7 with | [g7_0, g7_1], _ => exact ⟨g7_0, g7_1, rfl⟩
  have hp7 := hstep7.prem
  unfold_rules at hp7
  obtain ⟨⟨-, hAg1⟩, -, hInS⟩ := hp7
  -- `AgSt_H1` comes from `H_1`, from `AgSt_H0`, which `Setup` concludes with the device `'D1'`
  obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hAg1
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD8, -, -⟩ := hmem
  have hlen8 := hstep8.checks.1
  unfold_rules at hlen8
  obtain ⟨g8_0, rfl⟩ : ∃ g8_0, hs8 = [g8_0] := by
    match hs8, hlen8 with | [g8_0], _ => exact ⟨g8_0, rfl⟩
  have hp8 := hstep8.prem
  unfold_rules at hp8
  obtain ⟨-, hAg0⟩ := hp8
  obtain ⟨pre9, r9, σ9, hs9, c9, hc9, hstep9, hf9, -⟩ := fact_origin hes hAg0
  have hm9 := hstep9.mem
  rule_cases hm9
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc9; rw [hf9] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD9, -⟩ := hmem
  have hD : σ7 (⟨"D", .pub⟩ : Var) = pub "D1" := eD8.trans eD9
  rw [hD] at hInS
  -- `In_S('D1', H, <'b', b>)` comes from `!Sec`, from `Out_S`
  obtain ⟨pre10, r10, σ10, hs10, c10, hc10, hstep10, hf10, -⟩ := fact_origin hes hInS
  have hm10 := hstep10.mem
  rule_cases hm10
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc10; rw [hf10] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA10, -, ex10⟩ := hmem
  have hlen10 := hstep10.checks.1
  unfold_rules at hlen10
  obtain ⟨g10_0, rfl⟩ : ∃ g10_0, hs10 = [g10_0] := by
    match hs10, hlen10 with | [g10_0], _ => exact ⟨g10_0, rfl⟩
  have hp10 := hstep10.prem
  unfold_rules at hp10
  obtain ⟨-, hSec⟩ := hp10
  obtain ⟨pre11, r11, σ11, hs11, c11, hc11, hstep11, hf11, -⟩ := fact_origin hes hSec
  have hm11 := hstep11.mem
  rule_cases hm11
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc11; rw [hf11] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA11, -, ex11⟩ := hmem
  have hlen11 := hstep11.checks.1
  unfold_rules at hlen11
  obtain ⟨g11_0, rfl⟩ : ∃ g11_0, hs11 = [g11_0] := by
    match hs11, hlen11 with | [g11_0], _ => exact ⟨g11_0, rfl⟩
  have hp11 := hstep11.prem
  unfold_rules at hp11
  obtain ⟨-, hOutS⟩ := hp11
  rw [← ex11, ← ex10, ← eA11, ← eA10] at hOutS
  obtain ⟨pre12, r12, σ12, hs12, c12, hc12, hstep12, hf12, -⟩ := fact_origin hes hOutS
  have hm12 := hstep12.mem
  rule_cases hm12
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc12; rw [hf12] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'D1'` logs `Untrained('D1')`, but only `Setup` logs `Human`, for `'H1'`
    obtain ⟨eH12, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ12 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep12.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH12] at hU
    obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
    rw [actionAt_build hd] at hHum
    obtain ⟨riH, hriH, haH⟩ := hHum
    obtain ⟨preH, rH, σH, hsH, hstepH, -, -, hactH⟩ := user_action_origin hes hriH haH
    have hmH := hstepH.mem
    rule_cases hmH
    all_goals (unfold_rules at hactH; done)
  -- `D_1` sends `<'b', sg(encp(v, ~r, pkS), ~sskD)>`
  obtain ⟨-, -, eb12⟩ := hmem
  have hlen12 := hstep12.checks.1
  unfold_rules at hlen12
  obtain ⟨g12_0, g12_1, rfl⟩ : ∃ g12_0 g12_1, hs12 = [g12_0, g12_1] := by
    match hs12, hlen12 with | [g12_0, g12_1], _ => exact ⟨g12_0, g12_1, rfl⟩
  have hp12 := hstep12.prem
  unfold_rules at hp12
  obtain ⟨⟨-, hAgD⟩, -, hInV⟩ := hp12
  -- `AgSt_D0` comes from `Setup`, which logs `DeviceKey('D1', 'H1', ~sskD1)`
  obtain ⟨pre13, r13, σ13, hs13, c13, hc13, hstep13, hf13, -⟩ := fact_origin hes hAgD
  have hm13 := hstep13.mem
  rule_cases hm13
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc13; rw [hf13] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eD13, eH13, -, -, ek13⟩ := hmem
  have hA13 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ13 hs13 pre13.length).actions,
      ActionAt (build es) (pre13.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep13.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA13
  obtain ⟨-, -, -, hDK13, -⟩ := hA13
  -- the vote `v` that `D_1` received over `In_S('H1', 'D1', <'v', v>)`: from `!Sec`, from `Out_S`
  obtain ⟨pre14, r14, σ14, hs14, c14, hc14, hstep14, hf14, -⟩ := fact_origin hes hInV
  have hm14 := hstep14.mem
  rule_cases hm14
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc14; rw [hf14] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA14, eB14, ex14⟩ := hmem
  have hlen14 := hstep14.checks.1
  unfold_rules at hlen14
  obtain ⟨g14_0, rfl⟩ : ∃ g14_0, hs14 = [g14_0] := by
    match hs14, hlen14 with | [g14_0], _ => exact ⟨g14_0, rfl⟩
  have hp14 := hstep14.prem
  unfold_rules at hp14
  obtain ⟨-, hSecV⟩ := hp14
  rw [← eA14, ← eB14, ← ex14] at hSecV
  obtain ⟨pre15, r15, σ15, hs15, c15, hc15, hstep15, hf15, -⟩ := fact_origin hes hSecV
  have hm15 := hstep15.mem
  rule_cases hm15
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc15; rw [hf15] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA15, eB15, ex15⟩ := hmem
  have hlen15 := hstep15.checks.1
  unfold_rules at hlen15
  obtain ⟨g15_0, rfl⟩ : ∃ g15_0, hs15 = [g15_0] := by
    match hs15, hlen15 with | [g15_0], _ => exact ⟨g15_0, rfl⟩
  have hp15 := hstep15.prem
  unfold_rules at hp15
  obtain ⟨-, hOutV⟩ := hp15
  rw [← eA15, ← eB15, ← ex15, eH13, eD13] at hOutV
  obtain ⟨pre16, r16, σ16, hs16, c16, hc16, hstep16, hf16, -⟩ := fact_origin hes hOutV
  have hm16 := hstep16.mem
  rule_cases hm16
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc16; rw [hf16] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'H1'` logs `Untrained('H1')`
    obtain ⟨eH16, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ16 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep16.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH16] at hU
    exact (hInf _ hU).elim
  -- `H_1` sends the vote of its `AgSt_H0`, which `Setup` concludes
  obtain ⟨-, -, ev16⟩ := hmem
  have hlen16 := hstep16.checks.1
  unfold_rules at hlen16
  obtain ⟨g16_0, rfl⟩ : ∃ g16_0, hs16 = [g16_0] := by
    match hs16, hlen16 with | [g16_0], _ => exact ⟨g16_0, rfl⟩
  have hp16 := hstep16.prem
  unfold_rules at hp16
  obtain ⟨-, hAg16⟩ := hp16
  obtain ⟨pre17, r17, σ17, hs17, c17, hc17, hstep17, hf17, -⟩ := fact_origin hes hAg16
  have hm17 := hstep17.mem
  rule_cases hm17
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc17; rw [hf17] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ev17⟩ := hmem
  have hA17 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ17 hs17 pre17.length).actions,
      ActionAt (build es) (pre17.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep17.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA17
  obtain ⟨hSetup17, -⟩ := hA17
  -- the goal's `v` is the vote of a `Setup`, the same one by `OneSetup`
  rw [actionAt_build hd] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨pre18, r18, σ18, hs18, hstep18, -, rfl, hact18⟩ := user_action_origin hes hriG haG
  have hm18 := hstep18.mem
  rule_cases hm18
  all_goals try (unfold_rules at hact18; done)
  unfold_rules at hact18
  have hA18 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ18 hs18 pre18.length).actions,
      ActionAt (build es) (pre18.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep18.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA18
  obtain ⟨hSetup18, -⟩ := hA18
  have hpl : pre17.length = pre18.length := by have := hOne _ _ hSetup17 hSetup18; omega
  have hi := congrArg RuleInstance.actions (hstep17.inst_eq hstep18 hpl)
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hi
  obtain ⟨-, hv⟩ := pair_inj hact18
  -- the ballot on the board is `D_1`'s signature, with the key of `DeviceKey('D1', 'H1', ~sskD1)`
  refine ⟨σ3 (⟨"b", .msg⟩ : Var), ⟨_, _, hRec⟩, ?_⟩
  rw [eb7, eb12, ek13, ev16, ev17, hi.2, ← hv]
  exact ⟨_, _, _, rfl, _, _, hDK13⟩

/-- **`indivVerif_HE2`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE2_proof : indivVerif_HE2 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE2_model

/-- **`indivVerif_HE3`** of the derived DyLean model. -/
theorem indivVerif_HE3_model : DyLean.Holds indivVerif_HE3.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE3.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, hUHS, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, UntrainedHumanSetup.deep, updTime, updEnv, Term.ev] at hInf hOne hUHS
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n n' A hact hSend
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  -- `Claim('H1', 'IVHE3')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  obtain ⟨pre3, r3, σ3, hs3, hstep3, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · -- `H_Claim` logs `Untrained('H1')`
    have hU : ActionAt (build es) _ (LAction.user (⟨"Untrained", false, [σ3 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Claim.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- `H_3` reads `AgSt_H2('H1', <D, BB, v, b>)` and `In_A(BB, <'bs', b>)`
  have hlen3 := hstep3.checks.1
  unfold_rules at hlen3
  obtain ⟨g3_0, g3_1, rfl⟩ : ∃ g3_0 g3_1, hs3 = [g3_0, g3_1] := by
    match hs3, hlen3 with | [g3_0, g3_1], _ => exact ⟨g3_0, g3_1, rfl⟩
  have hp3 := hstep3.prem
  unfold_rules at hp3
  obtain ⟨⟨-, hAg⟩, -, hInA⟩ := hp3
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hInA
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA4, ex4⟩ := hmem
  -- `In_A` comes from `!Auth`, from `Out_A`, which `BB` concludes with `BB_rec` (`Setup` has another tag)
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
    match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hAuth⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hAuth
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA5, ex5⟩ := hmem
  have hlen5 := hstep5.checks.1
  unfold_rules at hlen5
  obtain ⟨g5_0, rfl⟩ : ∃ g5_0, hs5 = [g5_0] := by
    match hs5, hlen5 with | [g5_0], _ => exact ⟨g5_0, rfl⟩
  have hp5 := hstep5.prem
  unfold_rules at hp5
  obtain ⟨-, hOutA⟩ := hp5
  rw [← ex5, ← ex4] at hOutA
  obtain ⟨pre6, r6, σ6, hs6, c6, hc6, hstep6, hf6, -⟩ := fact_origin hes hOutA
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc6; rw [hf6] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eb6⟩ := hmem
  have hA6 : ∀ a ∈ ((Rule.model sig BB.deep).instAt σ6 hs6 pre6.length).actions,
      ActionAt (build es) (pre6.length + (Rule.model sig BB.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep6.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, BB.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA6
  obtain ⟨-, hRec, -⟩ := hA6
  rw [← eb6] at hRec
  -- `AgSt_H2` comes from `H_2`, which read the ballot from `In_S(D, 'H1', <'b', b>)`, and `AgSt_H1`
  obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hAg
  have hm7 := hstep7.mem
  rule_cases hm7
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, eb7⟩ := hmem
  have hlen7 := hstep7.checks.1
  unfold_rules at hlen7
  obtain ⟨g7_0, g7_1, rfl⟩ : ∃ g7_0 g7_1, hs7 = [g7_0, g7_1] := by
    match hs7, hlen7 with | [g7_0, g7_1], _ => exact ⟨g7_0, g7_1, rfl⟩
  have hp7 := hstep7.prem
  unfold_rules at hp7
  obtain ⟨⟨-, hAg1⟩, -, hInS⟩ := hp7
  -- `AgSt_H1` comes from `H_1`, from `AgSt_H0`, which `Setup` concludes with the device `'D1'`
  obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hAg1
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD8, -, -⟩ := hmem
  have hlen8 := hstep8.checks.1
  unfold_rules at hlen8
  obtain ⟨g8_0, rfl⟩ : ∃ g8_0, hs8 = [g8_0] := by
    match hs8, hlen8 with | [g8_0], _ => exact ⟨g8_0, rfl⟩
  have hp8 := hstep8.prem
  unfold_rules at hp8
  obtain ⟨-, hAg0⟩ := hp8
  obtain ⟨pre9, r9, σ9, hs9, c9, hc9, hstep9, hf9, -⟩ := fact_origin hes hAg0
  have hm9 := hstep9.mem
  rule_cases hm9
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc9; rw [hf9] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD9, -⟩ := hmem
  have hD : σ7 (⟨"D", .pub⟩ : Var) = pub "D1" := eD8.trans eD9
  rw [hD] at hInS
  -- `In_S('D1', H, <'b', b>)` comes from `!Sec`, from `Out_S`
  obtain ⟨pre10, r10, σ10, hs10, c10, hc10, hstep10, hf10, -⟩ := fact_origin hes hInS
  have hm10 := hstep10.mem
  rule_cases hm10
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc10; rw [hf10] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA10, -, ex10⟩ := hmem
  have hlen10 := hstep10.checks.1
  unfold_rules at hlen10
  obtain ⟨g10_0, rfl⟩ : ∃ g10_0, hs10 = [g10_0] := by
    match hs10, hlen10 with | [g10_0], _ => exact ⟨g10_0, rfl⟩
  have hp10 := hstep10.prem
  unfold_rules at hp10
  obtain ⟨-, hSec⟩ := hp10
  obtain ⟨pre11, r11, σ11, hs11, c11, hc11, hstep11, hf11, -⟩ := fact_origin hes hSec
  have hm11 := hstep11.mem
  rule_cases hm11
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc11; rw [hf11] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA11, -, ex11⟩ := hmem
  have hlen11 := hstep11.checks.1
  unfold_rules at hlen11
  obtain ⟨g11_0, rfl⟩ : ∃ g11_0, hs11 = [g11_0] := by
    match hs11, hlen11 with | [g11_0], _ => exact ⟨g11_0, rfl⟩
  have hp11 := hstep11.prem
  unfold_rules at hp11
  obtain ⟨-, hOutS⟩ := hp11
  rw [← ex11, ← ex10, ← eA11, ← eA10] at hOutS
  obtain ⟨pre12, r12, σ12, hs12, c12, hc12, hstep12, hf12, -⟩ := fact_origin hes hOutS
  have hm12 := hstep12.mem
  rule_cases hm12
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc12; rw [hf12] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'D1'` logs `Untrained('D1')`, but only `Setup` logs `Human`, for `'H1'`
    obtain ⟨eH12, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ12 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep12.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH12] at hU
    obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
    rw [actionAt_build hd] at hHum
    obtain ⟨riH, hriH, haH⟩ := hHum
    obtain ⟨preH, rH, σH, hsH, hstepH, -, -, hactH⟩ := user_action_origin hes hriH haH
    have hmH := hstepH.mem
    rule_cases hmH
    all_goals (unfold_rules at hactH; done)
  -- `D_1` sends `<'b', sg(encp(v, ~r, pkS), ~sskD)>`
  obtain ⟨-, -, eb12⟩ := hmem
  have hlen12 := hstep12.checks.1
  unfold_rules at hlen12
  obtain ⟨g12_0, g12_1, rfl⟩ : ∃ g12_0 g12_1, hs12 = [g12_0, g12_1] := by
    match hs12, hlen12 with | [g12_0, g12_1], _ => exact ⟨g12_0, g12_1, rfl⟩
  have hp12 := hstep12.prem
  unfold_rules at hp12
  obtain ⟨⟨-, hAgD⟩, -, hInV⟩ := hp12
  -- `AgSt_D0` comes from `Setup`, which logs `DeviceKey('D1', 'H1', ~sskD1)`
  obtain ⟨pre13, r13, σ13, hs13, c13, hc13, hstep13, hf13, -⟩ := fact_origin hes hAgD
  have hm13 := hstep13.mem
  rule_cases hm13
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc13; rw [hf13] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eD13, eH13, -, -, ek13⟩ := hmem
  have hA13 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ13 hs13 pre13.length).actions,
      ActionAt (build es) (pre13.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep13.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA13
  obtain ⟨-, -, -, hDK13, -⟩ := hA13
  -- the vote `v` that `D_1` received over `In_S('H1', 'D1', <'v', v>)`: from `!Sec`, from `Out_S`
  obtain ⟨pre14, r14, σ14, hs14, c14, hc14, hstep14, hf14, -⟩ := fact_origin hes hInV
  have hm14 := hstep14.mem
  rule_cases hm14
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc14; rw [hf14] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA14, eB14, ex14⟩ := hmem
  have hlen14 := hstep14.checks.1
  unfold_rules at hlen14
  obtain ⟨g14_0, rfl⟩ : ∃ g14_0, hs14 = [g14_0] := by
    match hs14, hlen14 with | [g14_0], _ => exact ⟨g14_0, rfl⟩
  have hp14 := hstep14.prem
  unfold_rules at hp14
  obtain ⟨-, hSecV⟩ := hp14
  rw [← eA14, ← eB14, ← ex14] at hSecV
  obtain ⟨pre15, r15, σ15, hs15, c15, hc15, hstep15, hf15, -⟩ := fact_origin hes hSecV
  have hm15 := hstep15.mem
  rule_cases hm15
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc15; rw [hf15] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA15, eB15, ex15⟩ := hmem
  have hlen15 := hstep15.checks.1
  unfold_rules at hlen15
  obtain ⟨g15_0, rfl⟩ : ∃ g15_0, hs15 = [g15_0] := by
    match hs15, hlen15 with | [g15_0], _ => exact ⟨g15_0, rfl⟩
  have hp15 := hstep15.prem
  unfold_rules at hp15
  obtain ⟨-, hOutV⟩ := hp15
  rw [← eA15, ← eB15, ← ex15, eH13, eD13] at hOutV
  obtain ⟨pre16, r16, σ16, hs16, c16, hc16, hstep16, hf16, -⟩ := fact_origin hes hOutV
  have hm16 := hstep16.mem
  rule_cases hm16
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc16; rw [hf16] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'H1'` logs `Untrained('H1')`
    obtain ⟨eH16, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ16 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep16.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH16] at hU
    exact (hInf _ hU).elim
  -- `H_1` sends the vote of its `AgSt_H0`, which `Setup` concludes
  obtain ⟨-, -, ev16⟩ := hmem
  have hlen16 := hstep16.checks.1
  unfold_rules at hlen16
  obtain ⟨g16_0, rfl⟩ : ∃ g16_0, hs16 = [g16_0] := by
    match hs16, hlen16 with | [g16_0], _ => exact ⟨g16_0, rfl⟩
  have hp16 := hstep16.prem
  unfold_rules at hp16
  obtain ⟨-, hAg16⟩ := hp16
  obtain ⟨pre17, r17, σ17, hs17, c17, hc17, hstep17, hf17, -⟩ := fact_origin hes hAg16
  have hm17 := hstep17.mem
  rule_cases hm17
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc17; rw [hf17] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ev17⟩ := hmem
  have hA17 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ17 hs17 pre17.length).actions,
      ActionAt (build es) (pre17.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep17.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA17
  obtain ⟨hSetup17, -⟩ := hA17
  -- `Send('H1', A, <'v', v>)` is logged by `H_1`; the untrained rules' `Send` logs `Untrained('H1')`
  rw [actionAt_build hd, show deep.sig = sig from rfl] at hSend
  obtain ⟨riS, hriS, haS⟩ := hSend
  obtain ⟨pre18, r18, σ18, hs18, hstep18, -, rfl, hact18⟩ := user_action_origin hes hriS haS
  have hm18 := hstep18.mem
  rule_cases hm18
  all_goals try (unfold_rules at hact18; done)
  all_goals unfold_rules at hact18
  · obtain ⟨eH18, -⟩ := hact18
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ18 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep18.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_I.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH18] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH18, -⟩ := hact18
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ18 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep18.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH18] at hU
    exact (hInf _ hU).elim

  obtain ⟨-, -, hv⟩ := hact18
  -- `H_1` sends the vote of its `AgSt_H0`, from `Setup`: the same `Setup` by `OneSetup`
  have hlen18 := hstep18.checks.1
  unfold_rules at hlen18
  obtain ⟨g18_0, rfl⟩ : ∃ g18_0, hs18 = [g18_0] := by
    match hs18, hlen18 with | [g18_0], _ => exact ⟨g18_0, rfl⟩
  have hp18 := hstep18.prem
  unfold_rules at hp18
  obtain ⟨-, hAg18⟩ := hp18
  obtain ⟨pre19, r19, σ19, hs19, c19, hc19, hstep19, hf19, -⟩ := fact_origin hes hAg18
  have hm19 := hstep19.mem
  rule_cases hm19
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc19; rw [hf19] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ev19⟩ := hmem
  have hA19 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ19 hs19 pre19.length).actions,
      ActionAt (build es) (pre19.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep19.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA19
  obtain ⟨hSetup19, -⟩ := hA19
  have hpl : pre17.length = pre19.length := by have := hOne _ _ hSetup17 hSetup19; omega
  have hi := congrArg RuleInstance.actions (hstep17.inst_eq hstep19 hpl)
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hi
  -- the ballot on the board is `D_1`'s signature, with the key of `DeviceKey('D1', 'H1', ~sskD1)`
  refine ⟨σ3 (⟨"b", .msg⟩ : Var), ⟨_, _, hRec⟩, ?_⟩
  rw [eb7, eb12, ek13, ev16, ev17, hi.2, ← ev19, ← hv]
  exact ⟨_, _, _, rfl, _, _, hDK13⟩

/-- **`indivVerif_HE3`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE3_proof : indivVerif_HE3 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE3_model

/-- **`indivVerif_HE`** of the derived DyLean model. -/
theorem indivVerif_HE_model : DyLean.Holds indivVerif_HE.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, hUHS, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, UntrainedHumanSetup.deep, updTime, updEnv, Term.ev] at hInf hOne hUHS
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n b n' n'' hact hGoal hHK
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  -- `Claim('H1', 'IVHE')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  obtain ⟨pre3, r3, σ3, hs3, hstep3, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · -- `H_Claim` logs `Untrained('H1')`
    have hU : ActionAt (build es) _ (LAction.user (⟨"Untrained", false, [σ3 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Claim.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- `H_3` reads `AgSt_H2('H1', <D, BB, v, b>)` and `In_A(BB, <'bs', b>)`
  have hlen3 := hstep3.checks.1
  unfold_rules at hlen3
  obtain ⟨g3_0, g3_1, rfl⟩ : ∃ g3_0 g3_1, hs3 = [g3_0, g3_1] := by
    match hs3, hlen3 with | [g3_0, g3_1], _ => exact ⟨g3_0, g3_1, rfl⟩
  have hp3 := hstep3.prem
  unfold_rules at hp3
  obtain ⟨⟨-, hAg⟩, -, hInA⟩ := hp3
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hInA
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA4, ex4⟩ := hmem
  -- `In_A` comes from `!Auth`, from `Out_A`, which `BB` concludes with `BB_rec` (`Setup` has another tag)
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
    match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hAuth⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hAuth
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA5, ex5⟩ := hmem
  have hlen5 := hstep5.checks.1
  unfold_rules at hlen5
  obtain ⟨g5_0, rfl⟩ : ∃ g5_0, hs5 = [g5_0] := by
    match hs5, hlen5 with | [g5_0], _ => exact ⟨g5_0, rfl⟩
  have hp5 := hstep5.prem
  unfold_rules at hp5
  obtain ⟨-, hOutA⟩ := hp5
  rw [← ex5, ← ex4] at hOutA
  obtain ⟨pre6, r6, σ6, hs6, c6, hc6, hstep6, hf6, -⟩ := fact_origin hes hOutA
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc6; rw [hf6] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eb6⟩ := hmem
  have hA6 : ∀ a ∈ ((Rule.model sig BB.deep).instAt σ6 hs6 pre6.length).actions,
      ActionAt (build es) (pre6.length + (Rule.model sig BB.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep6.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, BB.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA6
  obtain ⟨-, hRec, -⟩ := hA6
  rw [← eb6] at hRec
  -- `AgSt_H2` comes from `H_2`, which read the ballot from `In_S(D, 'H1', <'b', b>)`, and `AgSt_H1`
  obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hAg
  have hm7 := hstep7.mem
  rule_cases hm7
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, eb7⟩ := hmem
  have hlen7 := hstep7.checks.1
  unfold_rules at hlen7
  obtain ⟨g7_0, g7_1, rfl⟩ : ∃ g7_0 g7_1, hs7 = [g7_0, g7_1] := by
    match hs7, hlen7 with | [g7_0, g7_1], _ => exact ⟨g7_0, g7_1, rfl⟩
  have hp7 := hstep7.prem
  unfold_rules at hp7
  obtain ⟨⟨-, hAg1⟩, -, hInS⟩ := hp7
  -- `AgSt_H1` comes from `H_1`, from `AgSt_H0`, which `Setup` concludes with the device `'D1'`
  obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hAg1
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD8, -, -⟩ := hmem
  have hlen8 := hstep8.checks.1
  unfold_rules at hlen8
  obtain ⟨g8_0, rfl⟩ : ∃ g8_0, hs8 = [g8_0] := by
    match hs8, hlen8 with | [g8_0], _ => exact ⟨g8_0, rfl⟩
  have hp8 := hstep8.prem
  unfold_rules at hp8
  obtain ⟨-, hAg0⟩ := hp8
  obtain ⟨pre9, r9, σ9, hs9, c9, hc9, hstep9, hf9, -⟩ := fact_origin hes hAg0
  have hm9 := hstep9.mem
  rule_cases hm9
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc9; rw [hf9] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD9, -⟩ := hmem
  have hD : σ7 (⟨"D", .pub⟩ : Var) = pub "D1" := eD8.trans eD9
  rw [hD] at hInS
  -- `In_S('D1', H, <'b', b>)` comes from `!Sec`, from `Out_S`
  obtain ⟨pre10, r10, σ10, hs10, c10, hc10, hstep10, hf10, -⟩ := fact_origin hes hInS
  have hm10 := hstep10.mem
  rule_cases hm10
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc10; rw [hf10] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA10, -, ex10⟩ := hmem
  have hlen10 := hstep10.checks.1
  unfold_rules at hlen10
  obtain ⟨g10_0, rfl⟩ : ∃ g10_0, hs10 = [g10_0] := by
    match hs10, hlen10 with | [g10_0], _ => exact ⟨g10_0, rfl⟩
  have hp10 := hstep10.prem
  unfold_rules at hp10
  obtain ⟨-, hSec⟩ := hp10
  obtain ⟨pre11, r11, σ11, hs11, c11, hc11, hstep11, hf11, -⟩ := fact_origin hes hSec
  have hm11 := hstep11.mem
  rule_cases hm11
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc11; rw [hf11] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA11, -, ex11⟩ := hmem
  have hlen11 := hstep11.checks.1
  unfold_rules at hlen11
  obtain ⟨g11_0, rfl⟩ : ∃ g11_0, hs11 = [g11_0] := by
    match hs11, hlen11 with | [g11_0], _ => exact ⟨g11_0, rfl⟩
  have hp11 := hstep11.prem
  unfold_rules at hp11
  obtain ⟨-, hOutS⟩ := hp11
  rw [← ex11, ← ex10, ← eA11, ← eA10] at hOutS
  obtain ⟨pre12, r12, σ12, hs12, c12, hc12, hstep12, hf12, -⟩ := fact_origin hes hOutS
  have hm12 := hstep12.mem
  rule_cases hm12
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc12; rw [hf12] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'D1'` logs `Untrained('D1')`, but only `Setup` logs `Human`, for `'H1'`
    obtain ⟨eH12, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ12 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep12.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH12] at hU
    obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
    rw [actionAt_build hd] at hHum
    obtain ⟨riH, hriH, haH⟩ := hHum
    obtain ⟨preH, rH, σH, hsH, hstepH, -, -, hactH⟩ := user_action_origin hes hriH haH
    have hmH := hstepH.mem
    rule_cases hmH
    all_goals (unfold_rules at hactH; done)
  -- `D_1` sends `<'b', sg(encp(v, ~r, pkS), ~sskD)>`
  obtain ⟨-, -, eb12⟩ := hmem
  have hlen12 := hstep12.checks.1
  unfold_rules at hlen12
  obtain ⟨g12_0, g12_1, rfl⟩ : ∃ g12_0 g12_1, hs12 = [g12_0, g12_1] := by
    match hs12, hlen12 with | [g12_0, g12_1], _ => exact ⟨g12_0, g12_1, rfl⟩
  have hp12 := hstep12.prem
  unfold_rules at hp12
  obtain ⟨⟨-, hAgD⟩, -, hInV⟩ := hp12
  -- `AgSt_D0` comes from `Setup`, which logs `DeviceKey('D1', 'H1', ~sskD1)`
  obtain ⟨pre13, r13, σ13, hs13, c13, hc13, hstep13, hf13, -⟩ := fact_origin hes hAgD
  have hm13 := hstep13.mem
  rule_cases hm13
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc13; rw [hf13] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eD13, eH13, -, -, ek13⟩ := hmem
  have hA13 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ13 hs13 pre13.length).actions,
      ActionAt (build es) (pre13.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep13.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA13
  obtain ⟨-, -, -, hDK13, -⟩ := hA13
  -- the vote `v` that `D_1` received over `In_S('H1', 'D1', <'v', v>)`: from `!Sec`, from `Out_S`
  obtain ⟨pre14, r14, σ14, hs14, c14, hc14, hstep14, hf14, -⟩ := fact_origin hes hInV
  have hm14 := hstep14.mem
  rule_cases hm14
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc14; rw [hf14] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA14, eB14, ex14⟩ := hmem
  have hlen14 := hstep14.checks.1
  unfold_rules at hlen14
  obtain ⟨g14_0, rfl⟩ : ∃ g14_0, hs14 = [g14_0] := by
    match hs14, hlen14 with | [g14_0], _ => exact ⟨g14_0, rfl⟩
  have hp14 := hstep14.prem
  unfold_rules at hp14
  obtain ⟨-, hSecV⟩ := hp14
  rw [← eA14, ← eB14, ← ex14] at hSecV
  obtain ⟨pre15, r15, σ15, hs15, c15, hc15, hstep15, hf15, -⟩ := fact_origin hes hSecV
  have hm15 := hstep15.mem
  rule_cases hm15
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc15; rw [hf15] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA15, eB15, ex15⟩ := hmem
  have hlen15 := hstep15.checks.1
  unfold_rules at hlen15
  obtain ⟨g15_0, rfl⟩ : ∃ g15_0, hs15 = [g15_0] := by
    match hs15, hlen15 with | [g15_0], _ => exact ⟨g15_0, rfl⟩
  have hp15 := hstep15.prem
  unfold_rules at hp15
  obtain ⟨-, hOutV⟩ := hp15
  rw [← eA15, ← eB15, ← ex15, eH13, eD13] at hOutV
  obtain ⟨pre16, r16, σ16, hs16, c16, hc16, hstep16, hf16, -⟩ := fact_origin hes hOutV
  have hm16 := hstep16.mem
  rule_cases hm16
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc16; rw [hf16] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'H1'` logs `Untrained('H1')`
    obtain ⟨eH16, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ16 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep16.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH16] at hU
    exact (hInf _ hU).elim
  -- `H_1` sends the vote of its `AgSt_H0`, which `Setup` concludes
  obtain ⟨-, -, ev16⟩ := hmem
  have hlen16 := hstep16.checks.1
  unfold_rules at hlen16
  obtain ⟨g16_0, rfl⟩ : ∃ g16_0, hs16 = [g16_0] := by
    match hs16, hlen16 with | [g16_0], _ => exact ⟨g16_0, rfl⟩
  have hp16 := hstep16.prem
  unfold_rules at hp16
  obtain ⟨-, hAg16⟩ := hp16
  obtain ⟨pre17, r17, σ17, hs17, c17, hc17, hstep17, hf17, -⟩ := fact_origin hes hAg16
  have hm17 := hstep17.mem
  rule_cases hm17
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc17; rw [hf17] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ev17⟩ := hmem
  have hA17 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ17 hs17 pre17.length).actions,
      ActionAt (build es) (pre17.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep17.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA17
  obtain ⟨hSetup17, -⟩ := hA17
  -- the goal's `v` is the vote of a `Setup`, the same one by `OneSetup`
  rw [actionAt_build hd, show deep.sig = sig from rfl] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨pre18, r18, σ18, hs18, hstep18, -, rfl, hact18⟩ := user_action_origin hes hriG haG
  have hm18 := hstep18.mem
  rule_cases hm18
  all_goals try (unfold_rules at hact18; done)
  unfold_rules at hact18
  have hA18 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ18 hs18 pre18.length).actions,
      ActionAt (build es) (pre18.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep18.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA18
  obtain ⟨hSetup18, -⟩ := hA18
  have hpl : pre17.length = pre18.length := by have := hOne _ _ hSetup17 hSetup18; omega
  have hi := congrArg RuleInstance.actions (hstep17.inst_eq hstep18 hpl)
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hi
  -- `HK_event('H1', 'b', b)` is logged by `H_2` (the untrained rules log `Untrained('H1')`)
  rw [actionAt_build hd] at hHK
  obtain ⟨riK, hriK, haK⟩ := hHK
  obtain ⟨pre20, r20, σ20, hs20, hstep20, -, rfl, hact20⟩ := user_action_origin hes hriK haK
  have hm20 := hstep20.mem
  rule_cases hm20
  all_goals try (unfold_rules at hact20; done)
  all_goals unfold_rules at hact20
  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Fresh.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_I.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_A.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  obtain ⟨-, hb20⟩ := hact20
  -- `H_2` happens once (`onlyonce2`, the file's proof): it is the `H_2` before `H_3`
  have h2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData,
      deep]) (by decide +kernel)).1 onlyonce2_of_file
  simp only [DyLean.Holds, DSL.Holds, onlyonce2.deep, AllTraces, Theory.formula] at h2
  have h2' := h2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, DyLean.theoryData] at h2'
  have hA7 : ∀ a ∈ ((Rule.model sig H_2.deep).instAt σ7 [g7_0, g7_1] pre7.length).actions,
      ActionAt (build es) (pre7.length + (Rule.model sig H_2.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep7.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA7
  obtain ⟨-, -, hH2_7, -⟩ := hA7
  have hA20 : ∀ a ∈ ((Rule.model sig H_2.deep).instAt σ20 hs20 pre20.length).actions,
      ActionAt (build es) (pre20.length + (Rule.model sig H_2.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep20.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA20
  obtain ⟨-, -, hH2_20, -⟩ := hA20
  have hpl2 : pre7.length = pre20.length := by have := h2' _ _ hH2_7 hH2_20; omega
  have hi2 := congrArg RuleInstance.actions (hstep7.inst_eq hstep20 hpl2)
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hi2
  subst hb20
  rw [← hi2.2.1.2.2, ← eb7]
  -- the ballot on the board is `D_1`'s signature of the vote
  refine ⟨⟨_, _, hRec⟩, ?_⟩
  rw [eb7, eb12, ev16, ev17, hi.2, ← hact18]
  exact ⟨_, _, _, rfl⟩

/-- **`indivVerif_HE`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE_proof : indivVerif_HE :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE_model

/-- **`indivVerif_HE4`** of the derived DyLean model. -/
theorem indivVerif_HE4_model : DyLean.Holds indivVerif_HE4.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE4.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, hOne, hUHS, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_Infallible.deep,
    OneSetup.deep, UntrainedHumanSetup.deep, updTime, updEnv, Term.ev] at hInf hOne hUHS
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v i b j k l m n bs _ hGoal hact _ hHK _
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  -- `Claim('H1', 'IVHE4')` is logged by `H_3`, or by `H_Claim`, which logs `Untrained('H1')`
  obtain ⟨pre3, r3, σ3, hs3, hstep3, hpos, rfl, hact⟩ := user_action_origin hes hri ha
  have hm := hstep3.mem
  rule_cases hm
  all_goals try (unfold_rules at hact; done)
  all_goals unfold_rules at hact
  · -- `H_Claim` logs `Untrained('H1')`
    have hU : ActionAt (build es) _ (LAction.user (⟨"Untrained", false, [σ3 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep3.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Claim.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← hact.1] at hU
    exact (hInf _ hU).elim
  -- `H_3` reads `AgSt_H2('H1', <D, BB, v, b>)` and `In_A(BB, <'bs', b>)`
  have hlen3 := hstep3.checks.1
  unfold_rules at hlen3
  obtain ⟨g3_0, g3_1, rfl⟩ : ∃ g3_0 g3_1, hs3 = [g3_0, g3_1] := by
    match hs3, hlen3 with | [g3_0, g3_1], _ => exact ⟨g3_0, g3_1, rfl⟩
  have hp3 := hstep3.prem
  unfold_rules at hp3
  obtain ⟨⟨-, hAg⟩, -, hInA⟩ := hp3
  obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hInA
  have hm4 := hstep4.mem
  rule_cases hm4
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA4, ex4⟩ := hmem
  -- `In_A` comes from `!Auth`, from `Out_A`, which `BB` concludes with `BB_rec` (`Setup` has another tag)
  have hlen4 := hstep4.checks.1
  unfold_rules at hlen4
  obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
    match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
  have hp4 := hstep4.prem
  unfold_rules at hp4
  obtain ⟨-, hAuth⟩ := hp4
  obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hAuth
  have hm5 := hstep5.mem
  rule_cases hm5
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA5, ex5⟩ := hmem
  have hlen5 := hstep5.checks.1
  unfold_rules at hlen5
  obtain ⟨g5_0, rfl⟩ : ∃ g5_0, hs5 = [g5_0] := by
    match hs5, hlen5 with | [g5_0], _ => exact ⟨g5_0, rfl⟩
  have hp5 := hstep5.prem
  unfold_rules at hp5
  obtain ⟨-, hOutA⟩ := hp5
  rw [← ex5, ← ex4] at hOutA
  obtain ⟨pre6, r6, σ6, hs6, c6, hc6, hstep6, hf6, -⟩ := fact_origin hes hOutA
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc6; rw [hf6] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eb6⟩ := hmem
  have hA6 : ∀ a ∈ ((Rule.model sig BB.deep).instAt σ6 hs6 pre6.length).actions,
      ActionAt (build es) (pre6.length + (Rule.model sig BB.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep6.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, BB.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA6
  obtain ⟨-, hRec, -⟩ := hA6
  rw [← eb6] at hRec
  -- `AgSt_H2` comes from `H_2`, which read the ballot from `In_S(D, 'H1', <'b', b>)`, and `AgSt_H1`
  obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hAg
  have hm7 := hstep7.mem
  rule_cases hm7
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, eb7⟩ := hmem
  have hlen7 := hstep7.checks.1
  unfold_rules at hlen7
  obtain ⟨g7_0, g7_1, rfl⟩ : ∃ g7_0 g7_1, hs7 = [g7_0, g7_1] := by
    match hs7, hlen7 with | [g7_0, g7_1], _ => exact ⟨g7_0, g7_1, rfl⟩
  have hp7 := hstep7.prem
  unfold_rules at hp7
  obtain ⟨⟨-, hAg1⟩, -, hInS⟩ := hp7
  -- `AgSt_H1` comes from `H_1`, from `AgSt_H0`, which `Setup` concludes with the device `'D1'`
  obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hAg1
  have hm8 := hstep8.mem
  rule_cases hm8
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD8, -, -⟩ := hmem
  have hlen8 := hstep8.checks.1
  unfold_rules at hlen8
  obtain ⟨g8_0, rfl⟩ : ∃ g8_0, hs8 = [g8_0] := by
    match hs8, hlen8 with | [g8_0], _ => exact ⟨g8_0, rfl⟩
  have hp8 := hstep8.prem
  unfold_rules at hp8
  obtain ⟨-, hAg0⟩ := hp8
  obtain ⟨pre9, r9, σ9, hs9, c9, hc9, hstep9, hf9, -⟩ := fact_origin hes hAg0
  have hm9 := hstep9.mem
  rule_cases hm9
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc9; rw [hf9] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, eD9, -⟩ := hmem
  have hD : σ7 (⟨"D", .pub⟩ : Var) = pub "D1" := eD8.trans eD9
  rw [hD] at hInS
  -- `In_S('D1', H, <'b', b>)` comes from `!Sec`, from `Out_S`
  obtain ⟨pre10, r10, σ10, hs10, c10, hc10, hstep10, hf10, -⟩ := fact_origin hes hInS
  have hm10 := hstep10.mem
  rule_cases hm10
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc10; rw [hf10] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA10, -, ex10⟩ := hmem
  have hlen10 := hstep10.checks.1
  unfold_rules at hlen10
  obtain ⟨g10_0, rfl⟩ : ∃ g10_0, hs10 = [g10_0] := by
    match hs10, hlen10 with | [g10_0], _ => exact ⟨g10_0, rfl⟩
  have hp10 := hstep10.prem
  unfold_rules at hp10
  obtain ⟨-, hSec⟩ := hp10
  obtain ⟨pre11, r11, σ11, hs11, c11, hc11, hstep11, hf11, -⟩ := fact_origin hes hSec
  have hm11 := hstep11.mem
  rule_cases hm11
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc11; rw [hf11] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA11, -, ex11⟩ := hmem
  have hlen11 := hstep11.checks.1
  unfold_rules at hlen11
  obtain ⟨g11_0, rfl⟩ : ∃ g11_0, hs11 = [g11_0] := by
    match hs11, hlen11 with | [g11_0], _ => exact ⟨g11_0, rfl⟩
  have hp11 := hstep11.prem
  unfold_rules at hp11
  obtain ⟨-, hOutS⟩ := hp11
  rw [← ex11, ← ex10, ← eA11, ← eA10] at hOutS
  obtain ⟨pre12, r12, σ12, hs12, c12, hc12, hstep12, hf12, -⟩ := fact_origin hes hOutS
  have hm12 := hstep12.mem
  rule_cases hm12
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc12; rw [hf12] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'D1'` logs `Untrained('D1')`, but only `Setup` logs `Human`, for `'H1'`
    obtain ⟨eH12, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ12 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep12.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH12] at hU
    obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
    rw [actionAt_build hd] at hHum
    obtain ⟨riH, hriH, haH⟩ := hHum
    obtain ⟨preH, rH, σH, hsH, hstepH, -, -, hactH⟩ := user_action_origin hes hriH haH
    have hmH := hstepH.mem
    rule_cases hmH
    all_goals (unfold_rules at hactH; done)
  -- `D_1` sends `<'b', sg(encp(v, ~r, pkS), ~sskD)>`
  obtain ⟨-, -, eb12⟩ := hmem
  have hlen12 := hstep12.checks.1
  unfold_rules at hlen12
  obtain ⟨g12_0, g12_1, rfl⟩ : ∃ g12_0 g12_1, hs12 = [g12_0, g12_1] := by
    match hs12, hlen12 with | [g12_0, g12_1], _ => exact ⟨g12_0, g12_1, rfl⟩
  have hp12 := hstep12.prem
  unfold_rules at hp12
  obtain ⟨⟨-, hAgD⟩, -, hInV⟩ := hp12
  -- `AgSt_D0` comes from `Setup`, which logs `DeviceKey('D1', 'H1', ~sskD1)`
  obtain ⟨pre13, r13, σ13, hs13, c13, hc13, hstep13, hf13, -⟩ := fact_origin hes hAgD
  have hm13 := hstep13.mem
  rule_cases hm13
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc13; rw [hf13] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eD13, eH13, -, -, ek13⟩ := hmem
  have hA13 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ13 hs13 pre13.length).actions,
      ActionAt (build es) (pre13.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep13.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA13
  obtain ⟨-, -, -, hDK13, -⟩ := hA13
  -- the vote `v` that `D_1` received over `In_S('H1', 'D1', <'v', v>)`: from `!Sec`, from `Out_S`
  obtain ⟨pre14, r14, σ14, hs14, c14, hc14, hstep14, hf14, -⟩ := fact_origin hes hInV
  have hm14 := hstep14.mem
  rule_cases hm14
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc14; rw [hf14] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA14, eB14, ex14⟩ := hmem
  have hlen14 := hstep14.checks.1
  unfold_rules at hlen14
  obtain ⟨g14_0, rfl⟩ : ∃ g14_0, hs14 = [g14_0] := by
    match hs14, hlen14 with | [g14_0], _ => exact ⟨g14_0, rfl⟩
  have hp14 := hstep14.prem
  unfold_rules at hp14
  obtain ⟨-, hSecV⟩ := hp14
  rw [← eA14, ← eB14, ← ex14] at hSecV
  obtain ⟨pre15, r15, σ15, hs15, c15, hc15, hstep15, hf15, -⟩ := fact_origin hes hSecV
  have hm15 := hstep15.mem
  rule_cases hm15
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc15; rw [hf15] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨eA15, eB15, ex15⟩ := hmem
  have hlen15 := hstep15.checks.1
  unfold_rules at hlen15
  obtain ⟨g15_0, rfl⟩ : ∃ g15_0, hs15 = [g15_0] := by
    match hs15, hlen15 with | [g15_0], _ => exact ⟨g15_0, rfl⟩
  have hp15 := hstep15.prem
  unfold_rules at hp15
  obtain ⟨-, hOutV⟩ := hp15
  rw [← eA15, ← eB15, ← ex15, eH13, eD13] at hOutV
  obtain ⟨pre16, r16, σ16, hs16, c16, hc16, hstep16, hf16, -⟩ := fact_origin hes hOutV
  have hm16 := hstep16.mem
  rule_cases hm16
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc16; rw [hf16] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- `H_Send_S` by `'H1'` logs `Untrained('H1')`
    obtain ⟨eH16, -⟩ := hmem
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ16 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep16.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH16] at hU
    exact (hInf _ hU).elim
  -- `H_1` sends the vote of its `AgSt_H0`, which `Setup` concludes
  obtain ⟨-, -, ev16⟩ := hmem
  have hlen16 := hstep16.checks.1
  unfold_rules at hlen16
  obtain ⟨g16_0, rfl⟩ : ∃ g16_0, hs16 = [g16_0] := by
    match hs16, hlen16 with | [g16_0], _ => exact ⟨g16_0, rfl⟩
  have hp16 := hstep16.prem
  unfold_rules at hp16
  obtain ⟨-, hAg16⟩ := hp16
  obtain ⟨pre17, r17, σ17, hs17, c17, hc17, hstep17, hf17, -⟩ := fact_origin hes hAg16
  have hm17 := hstep17.mem
  rule_cases hm17
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc17; rw [hf17] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, ev17⟩ := hmem
  have hA17 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ17 hs17 pre17.length).actions,
      ActionAt (build es) (pre17.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep17.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA17
  obtain ⟨hSetup17, -⟩ := hA17
  -- the goal's `v` is the vote of a `Setup`, the same one by `OneSetup`
  rw [actionAt_build hd, show deep.sig = sig from rfl] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨pre18, r18, σ18, hs18, hstep18, -, rfl, hact18⟩ := user_action_origin hes hriG haG
  have hm18 := hstep18.mem
  rule_cases hm18
  all_goals try (unfold_rules at hact18; done)
  unfold_rules at hact18
  have hA18 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ18 hs18 pre18.length).actions,
      ActionAt (build es) (pre18.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep18.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA18
  obtain ⟨hSetup18, -⟩ := hA18
  have hpl : pre17.length = pre18.length := by have := hOne _ _ hSetup17 hSetup18; omega
  have hi := congrArg RuleInstance.actions (hstep17.inst_eq hstep18 hpl)
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hi
  -- `HK_event('H1', 'b', b)` is logged by `H_2` (the untrained rules log `Untrained('H1')`)
  rw [actionAt_build hd] at hHK
  obtain ⟨riK, hriK, haK⟩ := hHK
  obtain ⟨pre20, r20, σ20, hs20, hstep20, -, rfl, hact20⟩ := user_action_origin hes hriK haK
  have hm20 := hstep20.mem
  rule_cases hm20
  all_goals try (unfold_rules at hact20; done)
  all_goals unfold_rules at hact20
  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Fresh.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_I.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_S.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  · obtain ⟨eH20, -⟩ := hact20
    have hU : ActionAt (build es) _
        (LAction.user (⟨"Untrained", false, [σ20 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
      (actionAt_build hd es _ _).2 ⟨_, hstep20.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_A.deep, Rule.factE,
        Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
    rw [← eH20] at hU
    exact (hInf _ hU).elim

  obtain ⟨-, hb20⟩ := hact20
  -- `H_2` happens once (`onlyonce2`, the file's proof): it is the `H_2` before `H_3`
  have h2 := (DyLean.semantics_iff _ (by simp [DyLean.theoryData,
      deep]) (by decide +kernel)).1 onlyonce2_of_file
  simp only [DyLean.Holds, DSL.Holds, onlyonce2.deep, AllTraces, Theory.formula] at h2
  have h2' := h2 _ (by simpa only [DyLean.theoryData, Theory.transition] using hreach) hlin hres
  simp (config := {decide := true}) [Formula.dsl, updTime, DyLean.theoryData] at h2'
  have hA7 : ∀ a ∈ ((Rule.model sig H_2.deep).instAt σ7 [g7_0, g7_1] pre7.length).actions,
      ActionAt (build es) (pre7.length + (Rule.model sig H_2.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep7.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA7
  obtain ⟨-, -, hH2_7, -⟩ := hA7
  have hA20 : ∀ a ∈ ((Rule.model sig H_2.deep).instAt σ20 hs20 pre20.length).actions,
      ActionAt (build es) (pre20.length + (Rule.model sig H_2.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep20.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA20
  obtain ⟨-, -, hH2_20, -⟩ := hA20
  have hpl2 : pre7.length = pre20.length := by have := h2' _ _ hH2_7 hH2_20; omega
  have hi2 := congrArg RuleInstance.actions (hstep7.inst_eq hstep20 hpl2)
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hi2
  subst hb20
  rw [← hi2.2.1.2.2, ← eb7]
  -- the ballot on the board is `D_1`'s signature of the vote
  refine ⟨⟨_, _, hRec⟩, ?_⟩
  rw [eb7, eb12, ev16, ev17, hi.2, ← hact18]
  exact ⟨_, _, _, rfl⟩

/-- **`indivVerif_HE4`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE4_proof : indivVerif_HE4 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE4_model

end aletheaD_vot_HE_SmHh_infallible
