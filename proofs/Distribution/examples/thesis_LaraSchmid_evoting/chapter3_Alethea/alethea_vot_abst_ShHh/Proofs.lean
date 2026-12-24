/-
  Design document §16 (D70): `indivVerif_b`, `indivVerif_v` and `Tall_As_Rec` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_abst_ShHh.spthy`, without hypotheses.

  The single voter `'H1'` abstains: its vote in `AgSt_H0` (from `Setup`) is `'empty'`, and its device `D_1`
  returns the ballot `sg(encp('empty', x, pkS), h(<'H1', x>))` over the secure channel. The voter reads its
  ballot from `'BB'` (its board, from `Setup`), and only the `BB` step sends to `'BB'` with tag `'b'`
  (the server `S_1` sends as `'S'`, and `Setup` with tag `'spkDSG'`), logging `BB_rec`. In `Tall_As_Rec` the auditor's patterns
  give the witnesses: the lists come from the single `BB` step (`OneSetup`, `Linear`), and `spkDSG` from
  `Setup`, which logs `BB_pskDs`.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_abst_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace alethea_vot_abst_ShHh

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

theorem tuple4_inj {a b c d a' b' c' d' : Bytes} (h : ⟪a, b, c, d⟫ = ⟪a', b', c', d'⟫) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h' : ⟪a, ⟪b, c, d⟫⟫ = ⟪a', ⟪b', c', d'⟫⟫ := by
    simpa only [tuple] using h
  obtain ⟨h1, h2⟩ := tuple2_inj h'
  exact ⟨h1, tuple3_inj h2⟩

theorem tag_eq {s s' : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub s', b⟫) : s = s' ∧ a = b := by
  obtain ⟨h1, h2⟩ := tuple2_inj h
  exact ⟨pub_eq_pub.1 h1, h2⟩

theorem verzkp_inj {a b c d a' b' c' d' : Bytes} (h : verzkp(a, b, c, d) = verzkp(a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [TamarinDyLean.app_of_freeSym sig (by decide), TamarinDyLean.app_of_freeSym sig (by decide)] at h; simpa using (node_inj h).2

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

theorem act_in_inst {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hm⟩ := (actionAt_build trace_disjoint es _ _).1 h
  rw [hstep.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact hb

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

/-- The `Setup` step's facts: index `k`. -/
theorem setup_fact (hes : ReachableE rules es) {t : Nat} {f : Fact}
    (ht : es[t]? = some (.st (.user f)))
    (hf : ∀ r ∈ rules, r ≠ Setup → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 6),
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
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [ChanIn_A, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_A, List.getElem_cons_zero, Fact.In_A.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_A])
    simp only [ChanIn_A, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_A ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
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
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [ChanIn_S, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_S, List.getElem_cons_zero, Fact.In_S.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_S])
    simp only [ChanIn_S, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_S ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
    simp only [ChanOut_S, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_S, List.getElem_cons_zero, Fact.Sec.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_S])
      simp only [ChanOut_S, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2.1, hf.2.2, hf'.1, hf'.2.1, hf'.2.2]
      exact ⟨t2, ht2⟩

/-- A stored `Out_A(X, <tag, u>)`, from `Setup`, `S_1` or `BB`, as one of their conclusions. -/
theorem outA_origin (hes : ReachableE rules es) {t : Nat} {X : Bytes} {tag : String} {u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub tag, u⟫)))) :
    (∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 6),
      StepAt rules es pre Setup σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : S_1.Vars) (hs : List Nat) (k : Nat) (hk : k < 5),
      StepAt rules es pre S_1 σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (S_1.concs σ (freshVec pre.length S_1.nFresh))[k]'(by simp [S_1]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : BB.Vars) (hs : List Nat) (k : Nat) (hk : k < 4),
      StepAt rules es pre BB σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (BB.concs σ (freshVec pre.length BB.nFresh))[k]'(by simp [BB]; omega)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  · exact .inl ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf.symm⟩
  · exact .inr (.inl ⟨pre, σ, hs, c, by simpa [S_1] using hc, hstep, hf.symm⟩)
  · exact .inr (.inr ⟨pre, σ, hs, c, by simpa [BB] using hc, hstep, hf.symm⟩)

/-- `Out_A(X, <'spkDSG', u>)`: `Setup`'s, which logs `BB_pskDs(X, <'spkDSG', u>)`. -/
theorem outA_spk (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "spkDSG", u⟫)))) :
    ∃ b2, ActionAt (build es) b2 (LAction.user (Action.BB_pskDs X ⟪pub "spkDSG", u⟫)) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, k, hk, hstep, hf⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩ |
    ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · match k, hk with
    | 4, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      obtain ⟨rfl, hu⟩ := hf
      rw [hu]
      exact ⟨_, act_of_step hstep (by simp [Setup])⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ => simp [Setup] at hf
  · match k, hk with
    | 0, _ => simp [S_1] at hf
    | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'b', u>)`: the server's or the `BB` step's. -/
theorem outA_b (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "b", u⟫)))) :
    (∃ pre σ hs, StepAt rules es pre S_1 σ hs ∧ X = σ.S) ∨
    (∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = σ.ba) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, k, hk, hstep, hf⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩ |
    ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · match k, hk with
    | 4, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ => simp [Setup] at hf
  · match k, hk with
    | 0, _ => simp [S_1] at hf
    | 1, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1⟩
    | 2, _ | 3, _ | 4, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match k, hk with
    | 0, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'v', u>)`: the server's or the `BB` step's. -/
theorem outA_v (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "v", u⟫)))) :
    (∃ pre σ hs, StepAt rules es pre S_1 σ hs ∧ X = σ.S) ∨
    (∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = σ.va) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, k, hk, hstep, hf⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩ |
    ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · match k, hk with
    | 4, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ => simp [Setup] at hf
  · match k, hk with
    | 0, _ => simp [S_1] at hf
    | 3, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1⟩
    | 1, _ | 2, _ | 4, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match k, hk with
    | 2, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 0, _ | 1, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- The auditor's board is `'BB'` (its state `AgSt_A0` is `Setup`'s). -/
theorem a1_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_1 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_1])
  simp only [A_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 2, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_A0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => simp [Setup] at hf

/-- The server is `'S'` (its state `AgSt_S0` is `Setup`'s). -/
theorem s1_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_1 σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_1])
  simp only [S_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 5, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S0.injEq] at hf
    exact hf.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [Setup] at hf

theorem setup_unique (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)} {σ σ' : Setup.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p Setup σ hs) (h' : StepAt rules es p' Setup σ' hs') :
    p.length = p'.length := by
  have e1 := act_of_step h (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step h' (a := Action.Setup) (by simp [Setup])
  have := hos _ _ ⟨e1, e2⟩
  simp only [Setup] at this
  omega

theorem bb_state {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre BB σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, pub "spkDSG", σ.spkDa⟫))) ∧
      (BB.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [BB] using this
  match hs, hln with
  | [t, t1, t2, t3, t4], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [BB]))
    simp only [BB, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, BB, Prem.isLinear]⟩

theorem bb_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := bb_state h
  obtain ⟨t', ht', hlt'⟩ := bb_state h'
  have hns : ∀ r ∈ rules, r ≠ Setup → ∀ (σ : r.Vars) fr (X y : Bytes), Fact.AgSt_BB0 X y ∉ r.concs σ fr := by
    intro r hr hne σ fr X y hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := setup_fact hes ht' (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  have hk3 : k = 3 := by
    match k, hk with
    | 3, _ => rfl
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ => simp [Setup] at hf
  have hk3' : k' = 3 := by
    match k', hk' with
    | 3, _ => rfl
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ => simp [Setup] at hf'
  subst hk3 hk3'
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [BB] at this
  omega

theorem bb_concs (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') : σ.ba = σ'.ba ∧ σ.va = σ'.va := by
  have hp := bb_unique hes hl hos h h'
  have e0 := h.conc_eq h' hp 0 (by simp [BB]) (by simp [BB])
  have e2 := h.conc_eq h' hp 2 (by simp [BB]) (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at e0 e2
  exact ⟨(tag_eq e0.2).2, (tag_eq e2.2).2⟩

/-! ## The voter -/

/-- The `H_1` step: the voter `'H1'` with device `'D1'` and vote `'empty'` (its state `AgSt_H0` is `Setup`'s). -/
theorem h1_state (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_1 σ hs) : σ.H = pub "H1" ∧ σ.D = pub "D1" ∧ σ.BB = pub "BB" ∧ σ.v = pub "empty" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_1])
  simp only [H_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    obtain ⟨e1, e2, e3⟩ := tuple3_inj hf.2
    exact ⟨hf.1, e1, e2, e3⟩
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [Setup] at hf

/-- An `H_2` step: its state `AgSt_H1` is an `H_1` step's. -/
theorem h2_state (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_2.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_2 σ hs) : σ.H = pub "H1" ∧ σ.D = pub "D1" ∧ σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_2])
  simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ1, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [H_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_1, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf
    obtain ⟨e1, e2, -⟩ := tuple3_inj hf.2
    obtain ⟨h1, h2, h3, -⟩ := h1_state hes hq
    exact ⟨hf.1.trans h1, e1.trans h2, e2.trans h3⟩
  | 1, _ => simp [H_1] at hf

/-- The voter's state `AgSt_H2`: from an `H_2` step. -/
theorem h2_of (hes : ReachableE rules es) {t : Nat} {X d bb v b : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H2 X ⟪d, bb, v, b⟫)))) :
    ∃ (p2 : List (Entry Fact Action)) (σ2 : H_2.Vars) (hs2 : List Nat), StepAt rules es p2 H_2 σ2 hs2 ∧
      X = σ2.H ∧ bb = σ2.BB ∧ b = σ2.b := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_2 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [H_2, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf
    obtain ⟨-, e2, -, e4⟩ := tuple4_inj hf.2
    exact ⟨q, σ, hsq, hq, hf.1, e2, e4⟩

theorem outS_origin (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_S A B x)))) :
    (∃ pre σ hs, StepAt rules es pre H_1 σ hs ∧ A = σ.H) ∨
    (∃ pre σ hs, StepAt rules es pre D_1 σ hs ∧
      x = sg(encp(pub "empty", σ.x, σ.pkS), h(⟪σ.H, σ.x⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  · simp only [H_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_S.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1.symm⟩
  · simp only [D_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Out_S.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.2.2.symm⟩

end

/-! ## Individual verifiability -/

theorem indivVerif_b_proof : indivVerif_b := by
  rintro tr h hlin - H b j hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  simp only [H_3, List.mem_singleton, Action.Verify.injEq] at hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_3])
  simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨p2, σ2, hs2, hst2, -, hbb, -⟩ := h2_of hes ht0
  have hBB : σ.BB = pub "BB" := hbb.trans (h2_state hes hst2).2.2
  obtain ⟨t, -, ht⟩ := prem_get hst 1 (by simp [H_3])
  simp only [H_3, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  rcases outA_b hes ht' with ⟨ps, σs, hss, hs1, hX⟩ | ⟨pb, σb, hsb, hb1, -, hu⟩
  · rw [hBB, s1_agent hes hs1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  · refine ⟨σb.BB, pb.length + BB.nFresh, ?_⟩
    rw [hm.2.2, hu]
    exact act_of_step hb1 (by simp [BB])

theorem indivVerif_v_proof : indivVerif_v := by
  rintro tr h hlin hR H v i b j ⟨hi, hj⟩
  obtain ⟨BB', l, hrec⟩ := indivVerif_b_proof tr h hlin hR H b j hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  simp only [H_3, List.mem_singleton, Action.Verify.injEq] at hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_3])
  simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨p2, σ2, hs2, hst2, -, -, hb2⟩ := h2_of hes ht0
  obtain ⟨u, -, hu⟩ := prem_get hst2 1 (by simp [H_2])
  simp only [H_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu
  obtain ⟨u', hu'⟩ := inS_outS hes hu
  rcases outS_origin hes hu' with ⟨p1, σ1, hs1, hq1, hA⟩ | ⟨pd, σd, hsd, hqd, hbd⟩
  · rw [(h2_state hes hst2).2.1, (h1_state hes hq1).1] at hA; exact absurd (pub_eq_pub.1 hA) (by decide)
  obtain ⟨pv, rv, σv, hsv, hstv, -, hmv⟩ := step_of hes hi
  rcases mem_rules hstv.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hmv; done)
  simp only [H_1, List.mem_singleton, Action.Vote.injEq] at hmv
  refine ⟨BB', l, σd.x, σd.pkS, h(⟪σd.H, σd.x⟫), hrec, ?_⟩
  rw [hm.2.1, hb2, hbd, hmv.2, (h1_state hes hstv).2.2.2]

/-! ## `Tall_As_Rec` -/

theorem Tall_As_Rec_proof : Tall_As_Rec := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk xa ra ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h6
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.VerifyA2.injEq, reduceCtorEq, false_or] at hm
  have e1 := act_in_inst hst h1
  have e3 := act_in_inst hst h3
  have e4 := act_in_inst hst h4
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_spkDSG.injEq, Action.Learn_A_Vs.injEq,
    Action.Learn_A_Bs.injEq, reduceCtorEq, false_or] at e1 e3 e4
  have hspk := (tag_eq e1.2).2
  have hvotes := (tag_eq e3.2).2
  have hballots := (tag_eq e4.2).2
  obtain ⟨-, hbp, hva, -⟩ := verzkp_inj hm.2
  simp only [tuple] at hbp hva
  have hBB := a1_board hes hst
  -- the ballots, from the `BB` step
  obtain ⟨t1, -, ht1⟩ := prem_get hst 1 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨t1', ht1'⟩ := inA_outA hes ht1
  rcases outA_b hes ht1' with ⟨ps, σs, hss, hs1, hX⟩ | ⟨pb1, σb1, hsb1, hb1, hX1, hu1⟩
  · rw [hBB, s1_agent hes hs1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  -- the votes, from the `BB` step
  obtain ⟨t3, -, ht3⟩ := prem_get hst 3 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht3
  obtain ⟨t3', ht3'⟩ := inA_outA hes ht3
  rcases outA_v hes ht3' with ⟨ps, σs, hss, hs1, hX⟩ | ⟨pb3, σb3, hsb3, hb3, -, hu3⟩
  · rw [hBB, s1_agent hes hs1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  -- `spkDSG`, from `Setup`
  obtain ⟨t5, -, ht5⟩ := prem_get hst 5 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht5
  obtain ⟨t5', ht5'⟩ := inA_outA hes ht5
  obtain ⟨b2, hb2⟩ := outA_spk hes ht5'
  obtain ⟨-, ev⟩ := bb_concs hes hl hos hb1 hb3
  refine ⟨pb1.length + BB.nFresh, σ.BB, ra, σ.sskDa, b2, ?_, ?_, by rw [hspk]; exact hb2, hspk, ?_⟩
  · rw [hX1, hballots, hu1]; exact act_of_step hb1 (by simp [BB])
  · rw [hX1, hvotes, hu3, ← ev]; exact act_of_step hb1 (by simp [BB])
  · rw [hballots, ← hbp, hvotes, ← hva]

end alethea_vot_abst_ShHh
