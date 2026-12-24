/-
  Design document §16 (D70): `DRvoterT` and `DRvoterC` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_SmHh.spthy`
  (malicious server), without hypotheses.

  The voter's ballot `b` travels over the reliable channels (restrictions `Chan_R_HP`, `Chan_R_PS`,
  `Chan_R_SP`, `Chan_R_PH`) from its `H_2` step through the proxy `P` to the server step `S_1a`, which
  signs it with the server's key `skS` from `Setup`, and back through `P_2` to an `H_3` step of the voter,
  which logs `Evidence(b, sg(b, skS))`: the voter has a single `H_2` step (its states come from the
  single `Setup`, and states are linear), so the `H_3` step holds the same ballot. `Setup` logs
  `BB_pkS('BB', <'spkS', pk(skS)>)`. If the `BB` step posts `b`, the first disjunct holds; otherwise the
  second (`Faulty`) does, with the posted ballot.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.Theory
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.ThAletheaDRSmHhTallProofs

open DY Tamarin
open Tamarin.Notation

namespace aletheaDR_SmHh

section Evidence

variable {es : List (Entry Fact Action)}

theorem h1_state {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre H_1 σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_H0 σ.H ⟪σ.D, σ.P, σ.BB, σ.v⟫))) ∧
      (H_1.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [H_1] using this
  match hs, hln with
  | [t], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [H_1]))
    simp only [H_1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, H_1, Prem.isLinear]⟩

/-- **One `H_1` step**: it consumes the voter's state that the single `Setup` stores. -/
theorem h1_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : H_1.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p H_1 σ hs) (h' : StepAt rules es p' H_1 σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := h1_state h
  obtain ⟨t', ht', hlt'⟩ := h1_state h'
  have hns : ∀ r ∈ rules, r ≠ Setup → ∀ (σ : r.Vars) fr (X y : Bytes), Fact.AgSt_H0 X y ∉ r.concs σ fr := by
    intro r hr hne σ fr X y hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := setup_fact hes ht' (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  have hk0 : k = 0 := by
    match k, hk with
    | 0, _ => rfl
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf
  have hk0' : k' = 0 := by
    match k', hk' with
    | 0, _ => rfl
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf'
  subst hk0 hk0'
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [H_1] at this
  omega

theorem h2_state {pre : List (Entry Fact Action)} {σ : H_2.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre H_2 σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_H1 σ.H ⟪σ.D, σ.P, σ.BB, σ.v⟫))) ∧
      (H_2.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [H_2] using this
  match hs, hln with
  | [t, t1], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [H_2]))
    simp only [H_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, H_2, Prem.isLinear]⟩

/-- A stored fact of rule `r0` only, with its position. -/
theorem rule_fact_pos (hes : ReachableE rules es) {t : Nat} {f : Fact} (r0 : Rule Fact Action)
    (ht : es[t]? = some (.st (.user f))) (hf : ∀ r ∈ rules, r ≠ r0 → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : r0.Vars) (hs : List Nat) (k : Nat)
      (hk : k < (r0.concs σ (freshVec pre.length r0.nFresh)).length),
      StepAt rules es pre r0 σ hs ∧ f = (r0.concs σ (freshVec pre.length r0.nFresh))[k] ∧
      t = pre.length + r0.nFresh + 1 + k := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = r0
  · subst hr
    exact ⟨pre, σ, hs, c, hc, hstep, hf'.symm, rfl⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

/-- **One `H_2` step**: it consumes the state of the single `H_1` step. -/
theorem h2_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : H_2.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p H_2 σ hs) (h' : StepAt rules es p' H_2 σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := h2_state h
  obtain ⟨t', ht', hlt'⟩ := h2_state h'
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := rule_fact_pos hes H_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := rule_fact_pos hes H_1 ht' (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_1, List.length_cons, List.length_nil] at hk hk'
  have hk0 : k = 0 := by
    match k, hk with
    | 0, _ => rfl
    | 1, _ => simp [H_1] at hf
  have hk0' : k' = 0 := by
    match k', hk' with
    | 0, _ => rfl
    | 1, _ => simp [H_1] at hf'
  subst hk0 hk0'
  rw [h1_unique hes hl hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [H_2] at this
  omega

/-- Two `H_2` steps hold one ballot. -/
theorem h2_same (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : H_2.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p H_2 σ hs) (h' : StepAt rules es p' H_2 σ' hs') : σ.b = σ'.b := by
  have e := h.conc_eq h' (h2_unique hes hl hos h h') 0 (by simp [H_2]) (by simp [H_2])
  simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at e
  have e2 := tuple_inj' (by simp) e.2
  simp only [List.cons.injEq, and_true] at e2
  exact e2.2.2.2.2

/-- The ballot in the voter's state `AgSt_H3` is that of an `H_2` step. -/
theorem h3_h2 (hes : ReachableE rules es) {t : Nat} {X d p bb v b c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H3 X ⟪d, p, bb, v, b, c⟫)))) :
    ∃ (p2 : List (Entry Fact Action)) (σ2 : H_2.Vars) (hs2 : List Nat), StepAt rules es p2 H_2 σ2 hs2 ∧ b = σ2.b := by
  obtain ⟨q3, σ3, hs3, k3, hk3, hq3, hf3⟩ := only_rule_fact hes H_3 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_3, List.length_cons, List.length_nil] at hk3
  match k3, hk3 with
  | 0, _ =>
    simp only [H_3, List.getElem_cons_zero, Fact.AgSt_H3.injEq] at hf3
    have e3 := tuple_inj' (by simp) hf3.2
    simp only [List.cons.injEq, and_true] at e3
    obtain ⟨t2, -, ht2⟩ := prem_get hq3 0 (by simp [H_3])
    simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht2
    obtain ⟨q2, σ2, hs2, k2, hk2, hq2, hf2⟩ := only_rule_fact hes H_2 ht2 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
    simp only [H_2, List.length_cons, List.length_nil] at hk2
    match k2, hk2 with
    | 0, _ =>
      simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf2
      have e2 := tuple_inj' (by simp) hf2.2
      simp only [List.cons.injEq, and_true] at e2
      exact ⟨q2, σ2, hs2, hq2, e3.2.2.2.2.1.trans e2.2.2.2.2⟩
    | 1, _ => simp [H_2] at hf2

/-- The `BB` step's board is `'BB'` (its state `AgSt_BB0` is `Setup`'s). -/
theorem bb_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (h : StepAt rules es pre BB σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, ht, -⟩ := bb_state h
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 5, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_BB0.injEq] at hf
    exact hf.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf

/-- **The voter's evidence**: an `H_2` step's ballot `b` comes back as `Evidence(b, sg(b, skS))`, for the
    server key `skS` that `Setup` logs in `BB_pkS`. -/
theorem evidence (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    (hHP : Chan_R_HP (build es)) (hPS : Chan_R_PS (build es)) (hSP : Chan_R_SP (build es))
    (hPH : Chan_R_PH (build es)) {p2 : List (Entry Fact Action)} {σ2 : H_2.Vars} {hs2 : List Nat}
    (hst2 : StepAt rules es p2 H_2 σ2 hs2) :
    ∃ skS l m, ActionAt (build es) l (LAction.user (Action.Evidence σ2.b sg(σ2.b, skS))) ∧
      ActionAt (build es) m (LAction.user (Action.BB_pkS (pub "BB") ⟪pub "spkS", pk(skS)⟫)) := by
  -- the proxy received the ballot
  obtain ⟨k, hk⟩ := hHP _ _ _ _ (act_of_step hst2 (a := Action.Send_R_HP σ2.H σ2.P σ2.b) (by simp [H_2]))
  obtain ⟨pp, rp, σp, hsp, hstp, rfl, hmp⟩ := step_of hes hk
  rcases mem_rules hstp.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmp; done)
  simp only [P, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_HP.injEq, reduceCtorEq, false_or] at hmp
  -- the server received it
  obtain ⟨k', hk'⟩ := hPS _ _ _ _ (act_of_step hstp (a := Action.Send_R_PS σp.P σp.S σp.b) (by simp [P]))
  obtain ⟨ps, rs, σs, hss, hsts, rfl, hms⟩ := step_of hes hk'
  rcases mem_rules hsts.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hms; done)
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_PS.injEq, reduceCtorEq, false_or] at hms
  -- the proxy received the server's signature
  obtain ⟨k2, hk2⟩ := hSP _ _ _ _ (act_of_step hsts (a := Action.Send_R_SP σs.S σs.P
    sg(sg(encp(σs.va, σs.ra, pk(σs.skS)), σs.sskDa), σs.skS)) (by simp [S_1a]))
  obtain ⟨pq, rq, σq, hsq, hstq, rfl, hmq⟩ := step_of hes hk2
  rcases mem_rules hstq.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmq; done)
  simp only [P_2, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_SP.injEq, reduceCtorEq, false_or] at hmq
  -- the voter received it
  obtain ⟨k3, hk3⟩ := hPH _ _ _ _ (act_of_step hstq (a := Action.Send_R_PH σq.P σq.H σq.c) (by simp [P_2]))
  obtain ⟨p3, r3, σ3, hs3, hst3, rfl, hm3⟩ := step_of hes hk3
  rcases mem_rules hst3.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm3; done)
  simp only [H_3, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_PH.injEq, reduceCtorEq, false_or] at hm3
  -- the `H_3` step holds the ballot of the single `H_2` step
  obtain ⟨t0, -, ht0⟩ := prem_get hst3 0 (by simp [H_3])
  simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨q2, σ2', hs2', k4, hk4, hq2, hf2⟩ := only_rule_fact hes H_2 ht0 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_2, List.length_cons, List.length_nil] at hk4
  have hb3 : σ3.b = σ2.b := by
    match k4, hk4 with
    | 0, _ =>
      simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf2
      have e2 := tuple_inj' (by simp) hf2.2
      simp only [List.cons.injEq, and_true] at e2
      exact e2.2.2.2.2.trans (h2_same hes hl hos hq2 hst2)
    | 1, _ => simp [H_2] at hf2
  -- the server's key is `Setup`'s
  obtain ⟨t5, -, ht5⟩ := prem_get hsts 0 (by simp [S_1a])
  simp only [S_1a, List.getElem_cons_zero, Prem.fact] at ht5
  obtain ⟨qs, σqs, hsqs, k5, hk5, hqs, hf5, -⟩ := setup_fact hes ht5 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  have hskS : σs.skS = σqs.skS := by
    match k5, hk5 with
    | 9, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S0.injEq] at hf5
      exact (tuple2_inj hf5.2).1
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf5
  have hc : σ3.c = sg(σ2.b, σs.skS) := by rw [← hm3.2.2, ← hmq.2.2, hmp.2.2, hms.2.2]
  have hev := act_of_step hst3 (a := Action.Evidence σ3.b σ3.c) (by simp [H_3])
  rw [hb3, hc] at hev
  refine ⟨σs.skS, _, qs.length + Setup.nFresh, hev, ?_⟩
  rw [hskS]
  exact act_of_step hqs (by simp [Setup])

end Evidence

theorem DRvoterT_proof : DRvoterT := by
  rintro tr h hlin ⟨hHP, hPS, hSP, hPH, hos, -⟩ H b i j ⟨hi, hj, -⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of hes hi
  rcases mem_rules hst2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm2; done)
  simp only [H_2, List.mem_cons, List.not_mem_nil, or_false, Action.Ballot.injEq, reduceCtorEq, false_or] at hm2
  obtain ⟨pb, rb, σb, hsb, hstb, rfl, hmb⟩ := step_of hes hj
  rcases mem_rules hstb.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmb; done)
  by_cases he : b = σb.ba
  · exact .inl ⟨σb.BB, pb.length + BB.nFresh, by rw [he]; exact act_of_step hstb (by simp [BB])⟩
  · obtain ⟨skS, l, m, hev, hpk⟩ := evidence hes hl hos hHP hPS hSP hPH hst2
    refine .inr (.inl ⟨σb.BB, skS, pb.length + BB.nFresh, l, m, σb.ba, act_of_step hstb (by simp [BB]), he, ?_, ?_⟩)
    · rw [hm2.2]; exact hev
    · rw [bb_board hes hstb]; exact hpk

theorem DRvoterC_proof : DRvoterC := by
  rintro tr h hlin ⟨hHP, hPS, hSP, hPH, hos, -⟩ H b j b1 hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  simp only [H_4, List.mem_cons, List.not_mem_nil, or_false, Action.Verify.injEq, reduceCtorEq, false_or] at hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_4])
  simp only [H_4, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨p2, σ2, hs2, hst2, hb2⟩ := h3_h2 hes ht0
  -- the board the voter read from: a `BB` step
  obtain ⟨t, -, ht⟩ := prem_get hst 1 (by simp [H_4])
  simp only [H_4, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  rcases outA_origin hes ht' with ⟨q, σq, hsq, kk, hkk, hq, hf⟩ | ⟨q, σq, hsq, kk, hkk, hq, hf⟩
  · match kk, hkk with
    | 6, _ | 7, _ | 8, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
  · by_cases he : b = σq.ba
    · exact .inl ⟨σq.BB, q.length + BB.nFresh, by rw [he]; exact act_of_step hq (by simp [BB])⟩
    · obtain ⟨skS, l, m, hev, hpk⟩ := evidence hes hl hos hHP hPS hSP hPH hst2
      refine .inr (.inl ⟨σq.BB, skS, q.length + BB.nFresh, l, m, σq.ba, act_of_step hq (by simp [BB]), he, ?_, ?_⟩)
      · rw [hm.2.1, hb2]; exact hev
      · rw [bb_board hes hq]; exact hpk

end aletheaDR_SmHh
