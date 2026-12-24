/- Proofs about `aletheaD_vot_HE_SmHh.spthy` read with `-D=ruleBased`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh+ruleBased.spthy`,
design decision D414).

The flag `ruleBased` adds only restrictions: the configuration has the rules and the signature of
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
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.Variants.ruleBased.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhBallotProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhTallProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhProofs
import Tamarin.Proofs.Restrictions
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

namespace aletheaD_vot_HE_SmHh_ruleBased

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

end aletheaD_vot_HE_SmHh_ruleBased

#tamarin_dylean aletheaD_vot_HE_SmHh_ruleBased.deep as aletheaD_vot_HE_SmHh_ruleBased.DyLean

namespace aletheaD_vot_HE_SmHh_ruleBased.DyLean
#tamarin_model_correspondence
end aletheaD_vot_HE_SmHh_ruleBased.DyLean

namespace aletheaD_vot_HE_SmHh_ruleBased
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

set_option maxHeartbeats 1000000 in
/-- **The ballot that `'H1'` checks.** In a trace with a `Setup` for the vote `v` (it logs
    `Goal('H1', 'vote', <'v', v>)`), the guidelines give a ballot `m` on the board that is `D_1`'s
    signature of `v`, with the key of a `DeviceKey(D, 'H1', sskD)`; every ballot that `'H1'` knows
    under the tag `'b'` is `m`. -/
theorem ballot_of_setup {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hres : DyLean.theoryData.restrictionsHold (build es)) {n : Nat} {v : Bytes}
    (hGoal : ActionAt (build es) n
      (LAction.user (⟨"Goal", false, [pub "H1", pub "vote", appN sig "pair" [pub "v", v]]⟩ : DFact))) :
    ∃ m, (∃ BB l, ActionAt (build es) l
        (LAction.user (⟨"BB_rec", false, [BB, appN sig "pair" [pub "bs", m]]⟩ : DFact))) ∧
      (∃ r pkS sskD, m = appN sig "sg" [appN sig "encp" [v, r, pkS], sskD] ∧
        ∃ D d, ActionAt (build es) d (LAction.user (⟨"DeviceKey", false, [D, pub "H1", sskD]⟩ : DFact))) ∧
      ∀ k b, ActionAt (build es) k (LAction.user (⟨"HK_event", false, [pub "H1", pub "b", b]⟩ : DFact)) →
        b = m := by
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hRB, hNoOv, hGetFrom, hCompare, hOne, hUHS, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_RuleBased.deep,
    NoOverwrite.deep, GetFrom.deep, Compare.deep, OneSetup.deep, UntrainedHumanSetup.deep, updTime, updEnv,
    Term.ev, Term.evs] at hRB hNoOv hGetFrom hCompare hOne hUHS
  -- the `Setup`
  rw [actionAt_build hd] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hriG haG
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals try (unfold_rules at hact1; done)
  unfold_rules at hact1
  have hA1 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ1 hs1 pre1.length).actions,
      ActionAt (build es) (pre1.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep1.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA1
  obtain ⟨hSetup1, -, -, -, -, -, -, -, -, -, -, -, -, hHKv1, hInitD1, hInitBB1, -, hNoOv1, hGFbs1, hGFb1,
    hCmp1⟩ := hA1
  -- `GetFrom('H1', 'bs', 'BB')`: `'H1'` received `<'bs', m>` from `'BB'`, which `BB` put on the board
  obtain ⟨m, hRecvBB, l, hRec⟩ : ∃ m, (∃ j, ActionAt (build es) j (LAction.user (⟨"Receive", false,
      [pub "BB", pub "H1", appN sig "pair" [pub "bs", m]]⟩ : DFact))) ∧ ∃ l, ActionAt (build es) l
      (LAction.user (⟨"BB_rec", false, [pub "BB", appN sig "pair" [pub "bs", m]]⟩ : DFact)) := by
    obtain ⟨m, j2, hRecv2, hFrom2⟩ := hGetFrom _ _ _ _ _ hGFbs1 hInitBB1
    have hRecv2' := hRecv2
    rw [actionAt_build hd] at hRecv2' hFrom2
    obtain ⟨ri2, hri2, ha2⟩ := hRecv2'
    obtain ⟨ri2', hri2', hf2⟩ := hFrom2
    rw [hri2, Option.some.injEq, Entry.ev.injEq] at hri2'
    subst hri2'
    obtain ⟨pre2, r2, σ2, hs2, hstep2, -, rfl, hact2⟩ := user_action_origin hes hri2 ha2
    have hm2 := hstep2.mem
    rule_cases hm2
    all_goals try (unfold_rules at hact2; done)
    all_goals unfold_rules at hact2
    · -- `H_Receive_I` logs no `From`
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_I.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hf2

    · -- `H_Receive_S`: `Out_S('BB', 'H1', <'bs', m>)` comes from `H_Send_S` by `'BB'`, which is not a human
      obtain ⟨eA2, eH2, eT2, ex2⟩ := hact2
      have hlen2 := hstep2.checks.1
      unfold_rules at hlen2
      obtain ⟨g2_0, rfl⟩ : ∃ g2_0, hs2 = [g2_0] := by
        match hs2, hlen2 with | [g2_0], _ => exact ⟨g2_0, rfl⟩
      have hp2 := hstep2.prem
      unfold_rules at hp2
      obtain ⟨-, hIn2⟩ := hp2
      rw [← eA2, ← eH2, ← eT2, ← ex2] at hIn2
      obtain ⟨pre3, r3, σ3, hs3, c3, hc3, hstep3, hf3, -⟩ := fact_origin hes hIn2
      have hm3 := hstep3.mem
      rule_cases hm3
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc3; rw [hf3] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA3, eB3, ex3⟩ := hmem

      have hlen3 := hstep3.checks.1
      unfold_rules at hlen3
      obtain ⟨g3_0, rfl⟩ : ∃ g3_0, hs3 = [g3_0] := by
        match hs3, hlen3 with | [g3_0], _ => exact ⟨g3_0, rfl⟩
      have hp3 := hstep3.prem
      unfold_rules at hp3
      obtain ⟨-, hSec3⟩ := hp3

      obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hSec3
      have hm4 := hstep4.mem
      rule_cases hm4
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA4, eB4, ex4⟩ := hmem

      have hlen4 := hstep4.checks.1
      unfold_rules at hlen4
      obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
        match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
      have hp4 := hstep4.prem
      unfold_rules at hp4
      obtain ⟨-, hOut4⟩ := hp4
      rw [← eA4, ← eB4, ← ex4, ← eA3, ← eB3, ← ex3] at hOut4

      obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hOut4
      have hm5 := hstep5.mem
      rule_cases hm5
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eH5, -⟩ := hmem
      have hU : ActionAt (build es) _ (LAction.user (⟨"Untrained", false, [σ5 (⟨"H",
          .pub⟩ : Var)]⟩ : DFact)) :=
        (actionAt_build hd es _ _).2 ⟨_, hstep5.event, by
        simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
            Term.ev,
          Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
      rw [← eH5] at hU
      obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
      rw [actionAt_build hd] at hHum
      obtain ⟨riH, hriH, haH⟩ := hHum
      obtain ⟨preH, rH, σH, hsH, hstepH, -, -, hactH⟩ := user_action_origin hes hriH haH
      have hmH := hstepH.mem
      rule_cases hmH
      all_goals (unfold_rules at hactH; done)

    · -- `H_Receive_A`: `Out_A('BB', <'bs', m>)` comes from `BB`, which logs `BB_rec('BB', <'bs', m>)`
      obtain ⟨eA2, -, eT2, ex2⟩ := hact2
      have hlen2 := hstep2.checks.1
      unfold_rules at hlen2
      obtain ⟨g2_0, rfl⟩ : ∃ g2_0, hs2 = [g2_0] := by
        match hs2, hlen2 with | [g2_0], _ => exact ⟨g2_0, rfl⟩
      have hp2 := hstep2.prem
      unfold_rules at hp2
      obtain ⟨-, hIn2⟩ := hp2
      rw [← eA2, ← eT2, ← ex2] at hIn2
      obtain ⟨pre3, r3, σ3, hs3, c3, hc3, hstep3, hf3, -⟩ := fact_origin hes hIn2
      have hm3 := hstep3.mem
      rule_cases hm3
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc3; rw [hf3] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA3, ex3⟩ := hmem

      have hlen3 := hstep3.checks.1
      unfold_rules at hlen3
      obtain ⟨g3_0, rfl⟩ : ∃ g3_0, hs3 = [g3_0] := by
        match hs3, hlen3 with | [g3_0], _ => exact ⟨g3_0, rfl⟩
      have hp3 := hstep3.prem
      unfold_rules at hp3
      obtain ⟨-, hAuth3⟩ := hp3

      obtain ⟨pre4, r4, σ4, hs4, c4, hc4, hstep4, hf4, -⟩ := fact_origin hes hAuth3
      have hm4 := hstep4.mem
      rule_cases hm4
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc4; rw [hf4] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA4, ex4⟩ := hmem

      have hlen4 := hstep4.checks.1
      unfold_rules at hlen4
      obtain ⟨g4_0, rfl⟩ : ∃ g4_0, hs4 = [g4_0] := by
        match hs4, hlen4 with | [g4_0], _ => exact ⟨g4_0, rfl⟩
      have hp4 := hstep4.prem
      unfold_rules at hp4
      obtain ⟨-, hOut4⟩ := hp4
      rw [← eA4, ← ex4, ← eA3, ← ex3] at hOut4

      obtain ⟨pre5, r5, σ5, hs5, c5, hc5, hstep5, hf5, -⟩ := fact_origin hes hOut4
      have hm5 := hstep5.mem
      rule_cases hm5
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc5; rw [hf5] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eBB5, ex5⟩ := hmem
      have hA5 : ∀ a ∈ ((Rule.model sig BB.deep).instAt σ5 hs5 pre5.length).actions,
          ActionAt (build es) (pre5.length + (Rule.model sig BB.deep).nFresh) a :=
        fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep5.event, ha⟩
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, BB.deep, Rule.factE, Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA5
      obtain ⟨-, hRec, -⟩ := hA5
      rw [← eBB5, ← ex5] at hRec
      exact ⟨_, ⟨_, hRecv2⟩, _, hRec⟩
    · have hI : ActionAt (build es) _ (LAction.user (⟨"Infallible", false, [σ2 (⟨"H",
        .pub⟩ : Var)]⟩ : DFact)) :=
        (actionAt_build hd es _ _).2 ⟨_, hstep2.event, by
        simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_3.deep, Rule.factE, Term.ev,
          Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
      exact (hRB _ _ hI).elim

  -- `GetFrom('H1', 'b', 'D')`: `'H1'` received `<'b', m'>` from `'D1'`, `D_1`'s signature of the vote
  obtain ⟨jBB, hRecvBB⟩ := hRecvBB
  obtain ⟨m', ⟨k', hHKb⟩, hD⟩ : ∃ m', (∃ k, ActionAt (build es) k
      (LAction.user (⟨"HK_event", false, [pub "H1", pub "b", m']⟩ : DFact))) ∧
      ∃ r pkS sskD, m' = appN sig "sg" [appN sig "encp" [v, r, pkS], sskD] ∧
        ∃ D d, ActionAt (build es) d (LAction.user (⟨"DeviceKey", false, [D, pub "H1", sskD]⟩ : DFact)) := by
    obtain ⟨m', j6, hRecv6, hFrom6⟩ := hGetFrom _ _ _ _ _ hGFb1 hInitD1
    have hRecv6' := hRecv6
    rw [actionAt_build hd] at hRecv6' hFrom6
    obtain ⟨ri6, hri6, ha6⟩ := hRecv6'
    obtain ⟨ri6', hri6', hf6⟩ := hFrom6
    rw [hri6, Option.some.injEq, Entry.ev.injEq] at hri6'
    subst hri6'
    obtain ⟨pre6, r6, σ6, hs6, hstep6, -, rfl, hact6⟩ := user_action_origin hes hri6 ha6
    have hm6 := hstep6.mem
    rule_cases hm6
    all_goals try (unfold_rules at hact6; done)
    all_goals unfold_rules at hact6
    · -- `H_Receive_I` logs no `From`
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_I.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hf6

    · -- `H_Receive_S`: it logs `HK_event('H1', 'b', m')`; `Out_S('D1', 'H1', <'b', m'>)` comes from `D_1`
      obtain ⟨eA6, eH6, eT6, ex6⟩ := hact6
      have hA6 : ∀ a ∈ ((Rule.model sig H_Receive_S.deep).instAt σ6 hs6 pre6.length).actions,
          ActionAt (build es) (pre6.length + (Rule.model sig H_Receive_S.deep).nFresh) a :=
        fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep6.event, ha⟩
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_S.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA6
      obtain ⟨-, -, hHK6, -⟩ := hA6
      rw [← eH6, ← eT6, ← ex6] at hHK6
      have hlen6 := hstep6.checks.1
      unfold_rules at hlen6
      obtain ⟨g6_0, rfl⟩ : ∃ g6_0, hs6 = [g6_0] := by
        match hs6, hlen6 with | [g6_0], _ => exact ⟨g6_0, rfl⟩
      have hp6 := hstep6.prem
      unfold_rules at hp6
      obtain ⟨-, hIn6⟩ := hp6
      rw [← eA6, ← eH6, ← eT6, ← ex6] at hIn6
      obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hIn6
      have hm7 := hstep7.mem
      rule_cases hm7
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA7, eB7, ex7⟩ := hmem

      have hlen7 := hstep7.checks.1
      unfold_rules at hlen7
      obtain ⟨g7_0, rfl⟩ : ∃ g7_0, hs7 = [g7_0] := by
        match hs7, hlen7 with | [g7_0], _ => exact ⟨g7_0, rfl⟩
      have hp7 := hstep7.prem
      unfold_rules at hp7
      obtain ⟨-, hSec7⟩ := hp7

      obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hSec7
      have hm8 := hstep8.mem
      rule_cases hm8
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA8, eB8, ex8⟩ := hmem

      have hlen8 := hstep8.checks.1
      unfold_rules at hlen8
      obtain ⟨g8_0, rfl⟩ : ∃ g8_0, hs8 = [g8_0] := by
        match hs8, hlen8 with | [g8_0], _ => exact ⟨g8_0, rfl⟩
      have hp8 := hstep8.prem
      unfold_rules at hp8
      obtain ⟨-, hOut8⟩ := hp8
      rw [← eA8, ← eB8, ← ex8, ← eA7, ← eB7, ← ex7] at hOut8

      obtain ⟨pre9, r9, σ9, hs9, c9, hc9, hstep9, hf9, -⟩ := fact_origin hes hOut8
      have hm9 := hstep9.mem
      rule_cases hm9
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc9; rw [hf9] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      · -- `H_Send_S` by `'D1'`, which is not a human
        obtain ⟨eH9, -⟩ := hmem
        have hU : ActionAt (build es) _ (LAction.user (⟨"Untrained", false, [σ9 (⟨"H",
            .pub⟩ : Var)]⟩ : DFact)) :=
          (actionAt_build hd es _ _).2 ⟨_, hstep9.event, by
          simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
              Term.ev,
            Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
        rw [← eH9] at hU
        obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
        rw [actionAt_build hd] at hHum
        obtain ⟨riH, hriH, haH⟩ := hHum
        obtain ⟨preH, rH, σH, hsH, hstepH, -, -, hactH⟩ := user_action_origin hes hriH haH
        have hmH := hstepH.mem
        rule_cases hmH
        all_goals (unfold_rules at hactH; done)

      -- `D_1` with `AgSt_D0('D1', <'H1', 'S', pk(~skS), ~sskD1>)` of `Setup`, which logs `DeviceKey`
      obtain ⟨eD9, eH9, eb9⟩ := hmem
      have hlen9 := hstep9.checks.1
      unfold_rules at hlen9
      obtain ⟨g9_0, g9_1, rfl⟩ : ∃ g9_0 g9_1, hs9 = [g9_0, g9_1] := by
        match hs9, hlen9 with | [g9_0, g9_1], _ => exact ⟨g9_0, g9_1, rfl⟩
      have hp9 := hstep9.prem
      unfold_rules at hp9
      obtain ⟨⟨-, hAg9⟩, -, hInV9⟩ := hp9
      obtain ⟨pre10, r10, σ10, hs10, c10, hc10, hstep10, hf10, -⟩ := fact_origin hes hAg9
      have hm10 := hstep10.mem
      rule_cases hm10
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc10; rw [hf10] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨-, -, -, -, ek10⟩ := hmem
      have hA10 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ10 hs10 pre10.length).actions,
          ActionAt (build es) (pre10.length + (Rule.model sig Setup.deep).nFresh) a :=
        fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep10.event, ha⟩
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA10
      obtain ⟨-, -, -, hDK10, -⟩ := hA10
      -- the vote: `In_S('H1', 'D1', <'v', v>)` from `Out_S`, which `H_Send_S` by `'H1'` concludes from `!HK`
      rw [← eD9, ← eH9] at hInV9
      obtain ⟨pre11, r11, σ11, hs11, c11, hc11, hstep11, hf11, -⟩ := fact_origin hes hInV9
      have hm11 := hstep11.mem
      rule_cases hm11
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc11; rw [hf11] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA11, eB11, ex11⟩ := hmem

      have hlen11 := hstep11.checks.1
      unfold_rules at hlen11
      obtain ⟨g11_0, rfl⟩ : ∃ g11_0, hs11 = [g11_0] := by
        match hs11, hlen11 with | [g11_0], _ => exact ⟨g11_0, rfl⟩
      have hp11 := hstep11.prem
      unfold_rules at hp11
      obtain ⟨-, hSec11⟩ := hp11

      obtain ⟨pre12, r12, σ12, hs12, c12, hc12, hstep12, hf12, -⟩ := fact_origin hes hSec11
      have hm12 := hstep12.mem
      rule_cases hm12
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc12; rw [hf12] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA12, eB12, ex12⟩ := hmem

      have hlen12 := hstep12.checks.1
      unfold_rules at hlen12
      obtain ⟨g12_0, rfl⟩ : ∃ g12_0, hs12 = [g12_0] := by
        match hs12, hlen12 with | [g12_0], _ => exact ⟨g12_0, rfl⟩
      have hp12 := hstep12.prem
      unfold_rules at hp12
      obtain ⟨-, hOutV12⟩ := hp12
      rw [← eA12, ← eB12, ← ex12, ← eA11, ← eB11, ← ex11] at hOutV12

      obtain ⟨pre13, r13, σ13, hs13, c13, hc13, hstep13, hf13, -⟩ := fact_origin hes hOutV12
      have hm13 := hstep13.mem
      rule_cases hm13
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc13; rw [hf13] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      · obtain ⟨eH13, -, eT13, ex13⟩ := hmem
        have hlen13 := hstep13.checks.1
        unfold_rules at hlen13
        obtain ⟨g13_0, rfl⟩ : ∃ g13_0, hs13 = [g13_0] := by
          match hs13, hlen13 with | [g13_0], _ => exact ⟨g13_0, rfl⟩
        have hp13 := hstep13.prem
        unfold_rules at hp13
        obtain ⟨-, hHK13⟩ := hp13
        rw [← eH13, ← eT13, ← ex13] at hHK13
        have hvD : σ9 (⟨"v", .msg⟩ : Var) = σ1 (⟨"v1", .pub⟩ : Var) := by
          obtain ⟨pre14, r14, σ14, hs14, c14, hc14, hstep14, hf14, -⟩ := fact_origin hes hHK13
          have hm14 := hstep14.mem
          rule_cases hm14
          all_goals (have hmem : _ ∈ _ := List.getElem_mem hc14; rw [hf14] at hmem)
          all_goals try (unfold_rules at hmem; done)
          all_goals unfold_rules at hmem
          · -- `H_Fresh`
            obtain ⟨eH14, eT14, ex14⟩ := hmem
            have hA14 : ∀ a ∈ ((Rule.model sig H_Fresh.deep).instAt σ14 hs14 pre14.length).actions,
                ActionAt (build es) (pre14.length + (Rule.model sig H_Fresh.deep).nFresh) a :=
              fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep14.event, ha⟩
            simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Fresh.deep, Rule.factE,
                Term.ev,
              Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA14
            obtain ⟨-, hK, -⟩ := hA14
            rw [← eH14, ← eT14, ← ex14] at hK
            exact hNoOv _ _ _ _ _ _ hNoOv1 hK hHKv1
          · -- `H_Receive_I`
            obtain ⟨eH14, eT14, ex14⟩ := hmem
            have hA14 : ∀ a ∈ ((Rule.model sig H_Receive_I.deep).instAt σ14 hs14 pre14.length).actions,
                ActionAt (build es) (pre14.length + (Rule.model sig H_Receive_I.deep).nFresh) a :=
              fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep14.event, ha⟩
            simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_I.deep,
                Rule.factE, Term.ev,
              Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA14
            obtain ⟨-, hK, -⟩ := hA14
            rw [← eH14, ← eT14, ← ex14] at hK
            exact hNoOv _ _ _ _ _ _ hNoOv1 hK hHKv1
          · -- `H_Receive_S`
            obtain ⟨eH14, eT14, ex14⟩ := hmem
            have hA14 : ∀ a ∈ ((Rule.model sig H_Receive_S.deep).instAt σ14 hs14 pre14.length).actions,
                ActionAt (build es) (pre14.length + (Rule.model sig H_Receive_S.deep).nFresh) a :=
              fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep14.event, ha⟩
            simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_S.deep,
                Rule.factE, Term.ev,
              Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA14
            obtain ⟨-, -, hK, -⟩ := hA14
            rw [← eH14, ← eT14, ← ex14] at hK
            exact hNoOv _ _ _ _ _ _ hNoOv1 hK hHKv1
          · -- `H_Receive_A`
            obtain ⟨eH14, eT14, ex14⟩ := hmem
            have hA14 : ∀ a ∈ ((Rule.model sig H_Receive_A.deep).instAt σ14 hs14 pre14.length).actions,
                ActionAt (build es) (pre14.length + (Rule.model sig H_Receive_A.deep).nFresh) a :=
              fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep14.event, ha⟩
            simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_A.deep,
                Rule.factE, Term.ev,
              Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA14
            obtain ⟨-, -, hK, -⟩ := hA14
            rw [← eH14, ← eT14, ← ex14] at hK
            exact hNoOv _ _ _ _ _ _ hNoOv1 hK hHKv1
          -- `Setup` concludes `!HK('H1', 'v', $v1)` and logs `HK_event('H1', 'v', $v1)`
          have hA14 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ14 hs14 pre14.length).actions,
              ActionAt (build es) (pre14.length + (Rule.model sig Setup.deep).nFresh) a :=
            fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep14.event, ha⟩
          simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE,
              Term.ev,
            Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA14
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hK, -⟩ := hA14
          rw [← hmem] at hK
          exact hNoOv _ _ _ _ _ _ hNoOv1 hK hHKv1
        refine ⟨_, ⟨_, hHK6⟩, ?_⟩
        rw [eb9, ek10, hvD, ← hact1]
        exact ⟨_, _, _, rfl, _, _, hDK10⟩
      · have hI : ActionAt (build es) _ (LAction.user (⟨"Infallible", false, [σ13 (⟨"H",
          .pub⟩ : Var)]⟩ : DFact)) :=
          (actionAt_build hd es _ _).2 ⟨_, hstep13.event, by
          simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_1.deep, Rule.factE,
              Term.ev,
            Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
        exact (hRB _ _ hI).elim

    · -- `H_Receive_A`: no rule concludes `Out_A('D1', <'b', m'>)`
      obtain ⟨eA6, -, eT6, ex6⟩ := hact6
      have hlen6 := hstep6.checks.1
      unfold_rules at hlen6
      obtain ⟨g6_0, rfl⟩ : ∃ g6_0, hs6 = [g6_0] := by
        match hs6, hlen6 with | [g6_0], _ => exact ⟨g6_0, rfl⟩
      have hp6 := hstep6.prem
      unfold_rules at hp6
      obtain ⟨-, hIn6⟩ := hp6
      rw [← eA6, ← eT6, ← ex6] at hIn6
      obtain ⟨pre7, r7, σ7, hs7, c7, hc7, hstep7, hf7, -⟩ := fact_origin hes hIn6
      have hm7 := hstep7.mem
      rule_cases hm7
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc7; rw [hf7] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA7, ex7⟩ := hmem

      have hlen7 := hstep7.checks.1
      unfold_rules at hlen7
      obtain ⟨g7_0, rfl⟩ : ∃ g7_0, hs7 = [g7_0] := by
        match hs7, hlen7 with | [g7_0], _ => exact ⟨g7_0, rfl⟩
      have hp7 := hstep7.prem
      unfold_rules at hp7
      obtain ⟨-, hAuth7⟩ := hp7

      obtain ⟨pre8, r8, σ8, hs8, c8, hc8, hstep8, hf8, -⟩ := fact_origin hes hAuth7
      have hm8 := hstep8.mem
      rule_cases hm8
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc8; rw [hf8] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
      obtain ⟨eA8, ex8⟩ := hmem

      have hlen8 := hstep8.checks.1
      unfold_rules at hlen8
      obtain ⟨g8_0, rfl⟩ : ∃ g8_0, hs8 = [g8_0] := by
        match hs8, hlen8 with | [g8_0], _ => exact ⟨g8_0, rfl⟩
      have hp8 := hstep8.prem
      unfold_rules at hp8
      obtain ⟨-, hOut8⟩ := hp8
      rw [← eA8, ← ex8, ← eA7, ← ex7] at hOut8

      obtain ⟨pre9, r9, σ9, hs9, c9, hc9, hstep9, hf9, -⟩ := fact_origin hes hOut8
      have hm9 := hstep9.mem
      rule_cases hm9
      all_goals (have hmem : _ ∈ _ := List.getElem_mem hc9; rw [hf9] at hmem)
      all_goals try (unfold_rules at hmem; done)
      all_goals unfold_rules at hmem
    · have hI : ActionAt (build es) _ (LAction.user (⟨"Infallible", false, [σ6 (⟨"H",
        .pub⟩ : Var)]⟩ : DFact)) :=
        (actionAt_build hd es _ _).2 ⟨_, hstep6.event, by
        simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_2.deep, Rule.factE, Term.ev,
          Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
      exact (hRB _ _ hI).elim

  -- `Compare('H1', 'b', 'bs')`: the two ballots are one
  rw [hCompare _ _ _ _ _ _ _ _ hCmp1 hHKb hRecvBB] at hD
  exact ⟨m, ⟨_, _, hRec⟩, hD, fun k b hk => hCompare _ _ _ _ _ _ _ _ hCmp1 hk hRecvBB⟩

/-- **`indivVerif_HE`** of the derived DyLean model. -/
theorem indivVerif_HE_model : DyLean.Holds indivVerif_HE.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n b n' n'' _ hGoal hHK
  -- the `Setup` that logs `Goal('H1', 'IVHE', <<'v', 'b'>, <v, 'ukn'>>)` logs `Goal('H1', 'vote', <'v', v>)`
  rw [actionAt_build hd, show deep.sig = sig from rfl] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hriG haG
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals try (unfold_rules at hact1; done)
  unfold_rules at hact1
  have hA1 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ1 hs1 pre1.length).actions,
      ActionAt (build es) (pre1.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep1.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA1
  obtain ⟨-, -, -, -, -, -, -, -, hV, -⟩ := hA1
  rw [← hact1] at hV
  obtain ⟨m, hBB, ⟨r, pkS, sskD, hm, -⟩, hb⟩ := ballot_of_setup hes hres hV
  rw [hb _ _ hHK]
  exact ⟨hBB, r, pkS, sskD, hm⟩

/-- **`indivVerif_HE`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE_proof : indivVerif_HE :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE_model

/-- **`indivVerif_HE2`** of the derived DyLean model. -/
theorem indivVerif_HE2_model : DyLean.Holds indivVerif_HE2.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE2.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n n' _ hGoal
  -- the `Setup` that logs `Goal('H1', 'IVHE2', <'v', v>)` logs `Goal('H1', 'vote', <'v', v>)`
  rw [actionAt_build hd, show deep.sig = sig from rfl] at hGoal
  obtain ⟨riG, hriG, haG⟩ := hGoal
  obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hriG haG
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals try (unfold_rules at hact1; done)
  unfold_rules at hact1
  have hA1 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ1 hs1 pre1.length).actions,
      ActionAt (build es) (pre1.length + (Rule.model sig Setup.deep).nFresh) a :=
    fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep1.event, ha⟩
  simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
    Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA1
  obtain ⟨-, -, -, -, -, -, -, -, hV, -⟩ := hA1
  rw [← hact1] at hV
  obtain ⟨m, hBB, ⟨r, pkS, sskD, hm, D, d, hDK⟩, -⟩ := ballot_of_setup hes hres hV
  exact ⟨m, hBB, r, pkS, sskD, hm, D, d, hDK⟩

/-- **`indivVerif_HE2`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE2_proof : indivVerif_HE2 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE2_model

/-- A stored `!HK(H, t, x)` was concluded by a step that logged `HK_event(H, t, x)`. -/
theorem hk_event_of_hk {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {g : Nat} {h t x : Bytes}
    (hg : es[g]? = some (Entry.st (LFact.user (⟨"HK", true, [h, t, x]⟩ : DFact)))) :
    ∃ k, ActionAt (build es) k (LAction.user (⟨"HK_event", false, [h, t, x]⟩ : DFact)) := by
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes hg
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep1.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Fresh.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep1.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_I.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep1.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_S.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep1.event, by
      simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Receive_A.deep, Rule.factE,
          Term.ev,
        Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩⟩
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep1.event, by
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩⟩

/-- **`indivVerif_HE3`** of the derived DyLean model. -/
theorem indivVerif_HE3_model : DyLean.Holds indivVerif_HE3.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE3.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v n n' A _ hSend
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hRB, hNoOv, -, -, -, hUHS, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, DistinguishedHuman_RuleBased.deep,
    NoOverwrite.deep, UntrainedHumanSetup.deep, updTime, updEnv, Term.ev] at hRB hNoOv hUHS
  -- `Send('H1', A, <'v', v>)` is logged by `H_Send_I` or `H_Send_S` (`H_1` logs `Infallible('H1')`)
  rw [actionAt_build hd, show deep.sig = sig from rfl] at hSend
  obtain ⟨riS, hriS, haS⟩ := hSend
  obtain ⟨pre2, r2, σ2, hs2, hstep2, -, rfl, hact2⟩ := user_action_origin hes hriS haS
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals try (unfold_rules at hact2; done)
  all_goals unfold_rules at hact2
  · -- `H_Send_I`: `!HK('H1', 'v', v)` was logged by `HK_event`; `Untrained('H1')` needs `Human('H1')` of a
    -- `Setup`
    obtain ⟨eH2, -, eT2, ex2⟩ := hact2
    have hlen2 := hstep2.checks.1
    unfold_rules at hlen2
    obtain ⟨g2_0, rfl⟩ : ∃ g2_0, hs2 = [g2_0] := by
      match hs2, hlen2 with | [g2_0], _ => exact ⟨g2_0, rfl⟩
    have hp2 := hstep2.prem
    unfold_rules at hp2
    obtain ⟨-, hHK2⟩ := hp2
    rw [← eH2, ← eT2, ← ex2] at hHK2
    obtain ⟨k, hK⟩ := hk_event_of_hk hes hHK2
    have hA2 : ∀ a ∈ ((Rule.model sig H_Send_I.deep).instAt σ2 [g2_0] pre2.length).actions,
        ActionAt (build es) (pre2.length + (Rule.model sig H_Send_I.deep).nFresh) a :=
      fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep2.event, ha⟩
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_I.deep, Rule.factE,
        Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA2
    obtain ⟨-, hU⟩ := hA2
    rw [← eH2] at hU
    obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
    rw [actionAt_build hd] at hHum
    obtain ⟨riH, hriH, haH⟩ := hHum
    obtain ⟨pre3, r3, σ3, hs3, hstep3, -, rfl, hact3⟩ := user_action_origin hes hriH haH
    have hm3 := hstep3.mem
    rule_cases hm3
    all_goals try (unfold_rules at hact3; done)
    have hA3 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ3 hs3 pre3.length).actions,
        ActionAt (build es) (pre3.length + (Rule.model sig Setup.deep).nFresh) a :=
      fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep3.event, ha⟩
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA3
    obtain ⟨-, -, -, -, -, -, -, -, hV3, -, -, -, -, hHKv3, -, -, -, hNo3, -⟩ := hA3
    obtain ⟨m, hBB, ⟨r, pkS, sskD, hm, D, d, hDK⟩, -⟩ := ballot_of_setup hes hres hV3
    rw [← hNoOv _ _ _ _ _ _ hNo3 hK hHKv3] at hm
    exact ⟨m, hBB, r, pkS, sskD, hm, D, d, hDK⟩
  · -- `H_Send_S`: `!HK('H1', 'v', v)` was logged by `HK_event`; `Untrained('H1')` needs `Human('H1')` of a
    -- `Setup`
    obtain ⟨eH2, -, eT2, ex2⟩ := hact2
    have hlen2 := hstep2.checks.1
    unfold_rules at hlen2
    obtain ⟨g2_0, rfl⟩ : ∃ g2_0, hs2 = [g2_0] := by
      match hs2, hlen2 with | [g2_0], _ => exact ⟨g2_0, rfl⟩
    have hp2 := hstep2.prem
    unfold_rules at hp2
    obtain ⟨-, hHK2⟩ := hp2
    rw [← eH2, ← eT2, ← ex2] at hHK2
    obtain ⟨k, hK⟩ := hk_event_of_hk hes hHK2
    have hA2 : ∀ a ∈ ((Rule.model sig H_Send_S.deep).instAt σ2 [g2_0] pre2.length).actions,
        ActionAt (build es) (pre2.length + (Rule.model sig H_Send_S.deep).nFresh) a :=
      fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep2.event, ha⟩
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_Send_S.deep, Rule.factE,
        Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA2
    obtain ⟨-, -, hU⟩ := hA2
    rw [← eH2] at hU
    obtain ⟨t, hHum, -⟩ := hUHS _ _ hU
    rw [actionAt_build hd] at hHum
    obtain ⟨riH, hriH, haH⟩ := hHum
    obtain ⟨pre3, r3, σ3, hs3, hstep3, -, rfl, hact3⟩ := user_action_origin hes hriH haH
    have hm3 := hstep3.mem
    rule_cases hm3
    all_goals try (unfold_rules at hact3; done)
    have hA3 : ∀ a ∈ ((Rule.model sig Setup.deep).instAt σ3 hs3 pre3.length).actions,
        ActionAt (build es) (pre3.length + (Rule.model sig Setup.deep).nFresh) a :=
      fun a ha => (actionAt_build hd es _ _).2 ⟨_, hstep3.event, ha⟩
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, Setup.deep, Rule.factE, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] at hA3
    obtain ⟨-, -, -, -, -, -, -, -, hV3, -, -, -, -, hHKv3, -, -, -, hNo3, -⟩ := hA3
    obtain ⟨m, hBB, ⟨r, pkS, sskD, hm, D, d, hDK⟩, -⟩ := ballot_of_setup hes hres hV3
    rw [← hNoOv _ _ _ _ _ _ hNo3 hK hHKv3] at hm
    exact ⟨m, hBB, r, pkS, sskD, hm, D, d, hDK⟩
  have hI : ActionAt (build es) _ (LAction.user (⟨"Infallible", false, [σ2 (⟨"H", .pub⟩ : Var)]⟩ : DFact)) :=
    (actionAt_build hd es _ _).2 ⟨_, hstep2.event, by
    simp (config := {decide := true}) [Rule.instAt, mkInstance, Rule.model, H_1.deep, Rule.factE, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go]⟩
  exact (hRB _ _ hI).elim

/-- **`indivVerif_HE3`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE3_proof : indivVerif_HE3 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE3_model

/-- **`indivVerif_HE4`** of the derived DyLean model. -/
theorem indivVerif_HE4_model : DyLean.Holds indivVerif_HE4.deep := by
  simp only [DyLean.Holds, DSL.Holds, indivVerif_HE4.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, Term.evs, DyLean.theoryData]
  intro v i b j k l m n bs _ hGoal _ _ hHK _
  -- `Goal('H1', 'vote', <'v', v>)` is logged by a `Setup`
  rw [show deep.sig = sig from rfl] at hGoal
  obtain ⟨m, hBB, ⟨r, pkS, sskD, hm, -⟩, hb⟩ := ballot_of_setup hes hres hGoal
  rw [hb _ _ hHK]
  exact ⟨hBB, r, pkS, sskD, hm⟩

/-- **`indivVerif_HE4`**: the model's proof, carried over by `semantics_iff`. -/
theorem indivVerif_HE4_proof : indivVerif_HE4 :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 indivVerif_HE4_model

end aletheaD_vot_HE_SmHh_ruleBased
