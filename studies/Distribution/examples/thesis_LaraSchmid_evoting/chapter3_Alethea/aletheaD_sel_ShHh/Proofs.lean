/-
  Design document §16 (D70): `indivVerif_D_ps`, `indivVerif_D_sel` and `univVerif_sel` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_sel_ShHh.spthy`, without hypotheses.

  The voters and the auditor read the board `'BB'` (their states come from `Setup`) over the authentic
  channel. The server's `S_1b` and `S_2a`/`S_2b` send as `'S'` (their states come from `Setup`), so what
  `'BB'` sends comes from `BB_1` (tag `'spkDs'`), which logs `BB_spkDs`, or from `BB_2`
  (tag `'SG'`), which logs `BB_SG`; the environment sends constants, not pairs. The voter's
  pseudonym comes over the secure channel from its device `D_1`, which logs `PseudonymD`.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_sel_ShHh

#tamarin_disjointness

/-! ## Terms -/

theorem pair_node (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair_node, pair_node] at h; simpa using (node_inj h).2

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) : a = d ∧ b = e ∧ c = f := by
  have h' : ⟪a, ⟪b, c⟫⟫ = ⟪d, ⟪e, f⟫⟫ := by
    simpa only [tuple] using h
  obtain ⟨h1, h2⟩ := tuple2_inj h'
  exact ⟨h1, tuple2_inj h2⟩

theorem tag_eq {s s' : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub s', b⟫) : s = s' ∧ a = b := by
  obtain ⟨h1, h2⟩ := tuple2_inj h
  exact ⟨pub_eq_pub.1 h1, h2⟩

theorem tuple_cons' (x y : Bytes) (rest : List Bytes) :
    tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple_tail {x x' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
    (h : tuple sig (x :: r) = tuple sig (x' :: r')) : x = x' ∧ tuple sig r = tuple sig r' := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨y', ys', rfl⟩ := List.exists_cons_of_ne_nil hr'
  rw [tuple_cons', tuple_cons'] at h
  simpa using (node_inj h).2

theorem tuple_head' {a b a' b' : Bytes} {r r' : List Bytes}
    (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) : a = a' :=
  (tuple_tail (by simp) (by simp) h).1

theorem tuple_inj' : ∀ {xs ys : List Bytes}, xs.length = ys.length → tuple sig xs = tuple sig ys → xs = ys
  | [], [], _, _ => rfl
  | [x], [y], _, h => by simpa [tuple] using h
  | x :: x' :: xs, y :: y' :: ys, hl, h => by
    obtain ⟨h1, h2⟩ := tuple_tail (by simp) (by simp) h
    have := tuple_inj' (xs := x' :: xs) (ys := y' :: ys) (by simpa using hl) h2
    rw [h1, this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _ => by simp at hl

/-- A tuple is not a constant. -/
theorem tuple_ne_pub {a b : Bytes} {r : List Bytes} {s : String} : tuple sig (a :: b :: r) ≠ pub s := by
  rw [tuple_cons']; intro e
  have h := isPub_pub s
  rw [← e] at h
  simp [isPub, bytes_disjoint.lit_node] at h

/-! ## Origins -/

section

variable {es : List (Entry Fact Action)}

theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem only_rule_fact (hes : ReachableE rules es) {t : Nat} {f : Fact} (r0 : Rule Fact Action)
    (ht : es[t]? = some (.st (.user f))) (hf : ∀ r ∈ rules, r ≠ r0 → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : r0.Vars) (hs : List Nat) (k : Nat)
      (hk : k < (r0.concs σ (freshVec pre.length r0.nFresh)).length),
      StepAt rules es pre r0 σ hs ∧ f = (r0.concs σ (freshVec pre.length r0.nFresh))[k] := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = r0
  · subst hr
    exact ⟨pre, σ, hs, c, hc, hstep, hf'.symm⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

theorem setup_fact (hes : ReachableE rules es) {t : Nat} {f : Fact}
    (ht : es[t]? = some (.st (.user f)))
    (hf : ∀ r ∈ rules, r ≠ Setup → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 8),
      StepAt rules es pre Setup σ hs ∧ f = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega) ∧
      t = pre.length + Setup.nFresh + 1 + k := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = Setup
  · subst hr
    exact ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf'.symm, rfl⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

theorem inA_outA (hes : ReachableE rules es) {t : Nat} {X m : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X m)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_A X m))) := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes ChanIn_A ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [ChanIn_A, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_A, List.getElem_cons_zero, Fact.In_A.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_A])
    simp only [ChanIn_A, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_A ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
    simp only [ChanOut_A, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_A, List.getElem_cons_zero, Fact.Auth.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_A])
      simp only [ChanOut_A, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2, hf'.1, hf'.2]
      exact ⟨t2, ht2⟩

theorem inS_outS (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_S A B x)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_S A B x))) := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes ChanIn_S ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [ChanIn_S, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_S, List.getElem_cons_zero, Fact.In_S.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_S])
    simp only [ChanIn_S, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_S ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
    simp only [ChanOut_S, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_S, List.getElem_cons_zero, Fact.Sec.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_S])
      simp only [ChanOut_S, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2.1, hf.2.2, hf'.1, hf'.2.1, hf'.2.2]
      exact ⟨t2, ht2⟩

/-- The server is `'S'` (its states come from `Setup`'s `AgSt_S0`). -/
theorem s1a_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_1a.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_1a σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_1a])
  simp only [S_1a, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  match k, hk with
  | 2, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S0.injEq] at hf
    exact hf.1
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Setup] at hf

theorem s1b_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_1b.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_1b σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_1b])
  simp only [S_1b, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ1, hs1, k, hk, hq, hf⟩ := only_rule_fact hes S_1a ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [S_1a, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [S_1a, List.getElem_cons_zero, Fact.AgSt_S1.injEq] at hf
    exact hf.1.trans (s1a_agent hes hq)
  | 1, _ => simp [S_1a] at hf

theorem s1b_state_agent (hes : ReachableE rules es) {t : Nat} {X y : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_S1b X y)))) : X = pub "S" := by
  obtain ⟨q, σ1, hs1, k, hk, hq, hf⟩ := only_rule_fact hes S_1b ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [S_1b, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ => simp [S_1b] at hf
  | 1, _ =>
    simp only [S_1b, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S1b.injEq] at hf
    exact hf.1.trans (s1b_agent hes hq)

theorem s2a_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_2a.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_2a σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_2a])
  simp only [S_2a, List.getElem_cons_zero, Prem.fact] at ht
  exact s1b_state_agent hes ht

theorem s2b_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_2b.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_2b σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_2b])
  simp only [S_2b, List.getElem_cons_zero, Prem.fact] at ht
  exact s1b_state_agent hes ht

/-- The auditor's board is `'BB'` (its state `AgSt_A0` is `Setup`'s). -/
theorem a1_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_1 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_1])
  simp only [A_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  match k, hk with
  | 3, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_A0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Setup] at hf

/-- An `A_2` step's state `AgSt_A1` is an `A_1` step's. -/
theorem a2_state (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_2.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_2 σ hs) :
    ∃ (q : List (Entry Fact Action)) (σ1 : A_1.Vars) (hs1 : List Nat), StepAt rules es q A_1 σ1 hs1 ∧
      σ.BB = σ1.BB ∧ σ.spkDa = σ1.spkDa ∧ σ.spkDb = σ1.spkDb := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_2])
  simp only [A_2, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ1, hs1, k, hk, hq, hf⟩ := only_rule_fact hes A_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [A_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [A_1, List.getElem_cons_zero, Fact.AgSt_A1.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq, and_true, true_and] at e
    exact ⟨q, σ1, hs1, hq, e.2.1, e.2.2.2.1, e.2.2.2.2⟩
  | 1, _ => simp [A_1] at hf

/-- A voter's board is `'BB'` (its state `AgSt_H0` is `Setup`'s). -/
theorem h2_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_2.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_2 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_2])
  simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  match k, hk with
  | 6, _ | 7, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    exact (tuple2_inj hf.2).2
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [Setup] at hf

theorem h5_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_5.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_5 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_5])
  simp only [H_5, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ2, hs2, k, hk, hq, hf⟩ := only_rule_fact hes H_2 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [H_2, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf
    exact (tuple3_inj hf.2).2.1.trans (h2_board hes hq)

/-- An `H_9` step's state `AgSt_H2` is an `H_5` step's. -/
theorem h9_state (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_9.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_9 σ hs) :
    ∃ (q : List (Entry Fact Action)) (σ5 : H_5.Vars) (hs5 : List Nat), StepAt rules es q H_5 σ5 hs5 ∧
      σ.H = σ5.H ∧ σ.BB = σ5.BB ∧ σ.spkDD = σ5.spkDD := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_9])
  simp only [H_9, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ5, hs5, k, hk, hq, hf⟩ := only_rule_fact hes H_5 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [H_5, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_5, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq, and_true] at e
    exact ⟨q, σ5, hs5, hq, hf.1, e.2.1, e.2.2.2.1⟩

/-- **The voter's pseudonym**: from its device `D_1`, which logs `PseudonymD`. -/
theorem pseudonym_of (hes : ReachableE rules es) {t : Nat} {D H s : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_S D H ⟪pub "pseudonym", s⟫)))) :
    ∃ k, ActionAt (build es) k (LAction.user (Action.PseudonymD H s)) := by
  obtain ⟨t', ht'⟩ := inS_outS hes ht
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes D_1 ht' (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm)
  simp only [D_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ => simp [D_1] at hf
  | 1, _ =>
    simp only [D_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_S.injEq] at hf
    have e := hf.2.2
    rw [pair_node, TamarinDyLean.app_of_freeSym sig (f := "sg") (by decide)] at e
    exact absurd (node_inj e).1 (by decide)
  | 2, _ =>
    simp only [D_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_S.injEq] at hf
    rw [hf.2.1, (tag_eq hf.2.2).2]
    exact ⟨_, act_of_step hq (by simp [D_1])⟩

/-- **What `'BB'` sends with tag `'spkDs'`** comes from `BB_1`, which logs `BB_spkDs`. -/
theorem spkds_posted (hes : ReachableE rules es) {t : Nat} {X a b : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X ⟪pub "spkDs", a, b⟫)))) (hX : X = pub "BB") :
    ∃ j, ActionAt (build es) j (LAction.user (Action.BB_spkDs X ⟪pub "spkDs", a, b⟫)) := by
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht'
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm; done)
  all_goals simp only [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Fact.Out_A.injEq,
    reduceCtorEq, false_or] at hm
  all_goals first
    | exact absurd (pub_eq_pub.1 (tuple_head' hm.2)) (by decide)
    | exact absurd hm.2 tuple_ne_pub
    | exact absurd (pub_eq_pub.1 (hX.symm.trans (hm.1.trans (s1b_agent hes hstep)))) (by decide)
    | exact ⟨pre.length + BB_1.nFresh, by
        have e := act_of_step hstep (a := Action.BB_spkDs σ.BB ⟪pub "spkDs", σ.spkDa, σ.spkDb⟫) (by simp [BB_1])
        rw [hm.1, hm.2]; exact e⟩

/-- **What `'BB'` sends with tag `'SG'`** comes from `BB_2`, which logs `BB_SG`. -/
theorem sg_posted (hes : ReachableE rules es) {t : Nat} {X s : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X ⟪pub "SG", s⟫)))) (hX : X = pub "BB") :
    ∃ j, ActionAt (build es) j (LAction.user (Action.BB_SG X ⟪pub "SG", s⟫)) := by
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht'
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm; done)
  all_goals simp only [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Fact.Out_A.injEq,
    reduceCtorEq, false_or] at hm
  all_goals first
    | exact absurd (pub_eq_pub.1 (tuple_head' hm.2)) (by decide)
    | exact absurd hm.2 tuple_ne_pub
    | exact absurd (pub_eq_pub.1 (hX.symm.trans (hm.1.trans (s2a_agent hes hstep)))) (by decide)
    | exact absurd (pub_eq_pub.1 (hX.symm.trans (hm.1.trans (s2b_agent hes hstep)))) (by decide)
    | exact ⟨pre.length + BB_2.nFresh, by
        have e := act_of_step hstep (a := Action.BB_SG σ.BB ⟪pub "SG", σ.spkDsel⟫) (by simp [BB_2])
        rw [hm.1, hm.2]; exact e⟩

end

/-! ## The lemmas -/

theorem indivVerif_D_ps_proof : indivVerif_D_ps := by
  intro tr h hlin hR
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have core : ∀ {pre : List (Entry Fact Action)} {σ : H_5.Vars} {hs : List Nat}, StepAt rules es pre H_5 σ hs →
      (∃ j, ActionAt (build es) j (LAction.user (Action.BB_spkDs σ.BB ⟪pub "spkDs", σ.spkDa, σ.spkDb⟫))) ∧
      ∃ k, ActionAt (build es) k (LAction.user (Action.PseudonymD σ.H σ.spkDD)) := by
    intro pre σ hs hst
    obtain ⟨t2, -, ht2⟩ := prem_get hst 2 (by simp [H_5])
    simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht2
    obtain ⟨t1, -, ht1⟩ := prem_get hst 1 (by simp [H_5])
    simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
    exact ⟨spkds_posted hes ht2 (h5_board hes hst), pseudonym_of hes ht1⟩
  refine ⟨?_, ?_⟩
  · rintro H spkDD spkDb i hi
    obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm; done)
    simp only [H_5, List.mem_singleton, Action.Verify_spkDD.injEq] at hm
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := core hst
    refine .inl ⟨σ.BB, σ.spkDb, j, k, ?_, ?_⟩
    · rw [hm.2.2.1]; exact hj
    · rw [hm.1, hm.2.1]; exact hk
  · rintro H spkDD spkDb i hi
    obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm; done)
    simp only [H_5, List.mem_singleton, Action.Verify_spkDD.injEq] at hm
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := core hst
    refine .inr ⟨σ.BB, σ.spkDa, j, k, ?_, ?_⟩
    · rw [hm.2.2.2]; exact hj
    · rw [hm.1, hm.2.1]; exact hk

theorem indivVerif_D_sel_proof : indivVerif_D_sel := by
  rintro tr h hlin hR H spkDD i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm; done)
  simp only [H_9, List.mem_singleton, Action.Sel.injEq] at hm
  obtain ⟨q, σ5, hs5, hst5, hH, hBB, hDD⟩ := h9_state hes hst
  obtain ⟨t1, -, ht1⟩ := prem_get hst 1 (by simp [H_9])
  simp only [H_9, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨j, hj⟩ := sg_posted hes ht1 (hBB.trans (h5_board hes hst5))
  obtain ⟨t5, -, ht5⟩ := prem_get hst5 1 (by simp [H_5])
  simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht5
  obtain ⟨k, hk⟩ := pseudonym_of hes ht5
  refine ⟨σ.BB, j, k, ?_, ?_⟩
  · rw [hm.2.2]; exact hj
  · rw [hm.1, hm.2.1, hH, hDD]; exact hk

theorem univVerif_sel_proof : univVerif_sel := by
  intro tr h hlin hR
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have core : ∀ {A s v a b : Bytes} {i : Nat}, ActionAt (build es) i (LAction.user (Action.Verify_SG A s v a b)) →
      ∃ BB b1 b2, ActionAt (build es) b1 (LAction.user (Action.BB_spkDs BB ⟪pub "spkDs", a, b⟫)) ∧
        ActionAt (build es) b2 (LAction.user (Action.BB_SG BB ⟪pub "SG", s⟫)) := by
    intro A s v a b i hi
    obtain ⟨pre, rr, σ, hs, hst, rfl, hm⟩ := step_of hes hi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, D_1, H_2, S_1a, S_1b, BB_1, A_1, H_5, environment_1, environment_2, S_2a, S_2b, BB_2, H_9, A_2] at hm; done)
    simp only [A_2, List.mem_singleton, Action.Verify_SG.injEq] at hm
    obtain ⟨q, σ1, hs1, hst1, hBB, ha, hb⟩ := a2_state hes hst
    obtain ⟨t1, -, ht1⟩ := prem_get hst1 1 (by simp [A_1])
    simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
    have hB1 := a1_board hes hst1
    obtain ⟨b1, hb1⟩ := spkds_posted hes ht1 hB1
    obtain ⟨t2, -, ht2⟩ := prem_get hst 1 (by simp [A_2])
    simp only [A_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht2
    obtain ⟨b2, hb2⟩ := sg_posted hes ht2 (hBB.trans hB1)
    refine ⟨σ.BB, b1, b2, ?_, ?_⟩
    · rw [hm.2.2.2.1, hm.2.2.2.2, ha, hb, hBB]; exact hb1
    · rw [hm.2.1]; exact hb2
  rintro A spkD1 spkD2 a1 h1
  obtain ⟨BB, b1, b2, e1, e2⟩ := core h1
  exact ⟨BB, b1, b2, e1, e2, fun _ _ _ _ h2 => core h2⟩

end aletheaD_sel_ShHh
