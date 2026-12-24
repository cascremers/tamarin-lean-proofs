/-
  Design document §16 (D70): `injectivity` of `examples/csf17/keylessssl-modified.spthy`, from the
  origin lemmas, `Linear` and the restriction `Eq_testing`, without hypotheses; the argument of
  `CounterProtocolInjProofs`.

  `Injectivity(id, a, b)` is logged by `BindState_C`/`BindState_W` (`'nonce'`, `'0'`; storing the
  first state of `id`) and by the steps of the client and server chains, which consume a state of
  `id` and (except `W_detect`) store the next. A step's output is a fresh nonce carried by the state
  it stores (`C_0`, `C_1`, `W_0`) or a counter carried by it (`'0'`, `C_2`, `W_session`, whose new
  counter is `S(cw)` by `Eq_testing`); inputs are the nonces and counters of consumed states. So the
  step whose input is a step's output consumes the state it stores, and a third step of `id` strictly
  between them would overlap it (or be the session's first step, before both).
-/
import Distribution.examples.csf17.keylessssl_modified.Theory
import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessProofs
import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessCountProofs

open DY Tamarin
open Tamarin.Notation

namespace Keyless_SSL_Modified

section

variable {es : List (Entry Fact Action)}

theorem fresh_ne_S {n : Nat} {k : Bytes} (h : freshValue n 32 = S(k)) : False := by
  rw [S_node] at h
  have := isFresh_freshValue n
  rw [h] at this
  simp [isFresh, bytes_disjoint.rnd_node] at this

theorem fresh_ne_pub {n : Nat} {s : String} (h : freshValue n 32 = pub s) : False := by
  have := isFresh_freshValue n
  rw [h] at this
  simp [isFresh, pub, bytes_disjoint.rnd_lit] at this

/-- Counters: `'0'` or `S(…)`. -/
def Ctr (c : Bytes) : Prop := c = pub "0" ∨ ∃ k, c = S(k)

theorem ctr_ne_fresh {c : Bytes} {n : Nat} (hc : Ctr c) (h : c = freshValue n 32) : False := by
  rcases hc with rfl | ⟨k, rfl⟩
  · exact fresh_ne_pub h.symm
  · exact fresh_ne_S h.symm

theorem ctr_ne_nonce {c : Bytes} (hc : Ctr c) (h : c = pub "nonce") : False := by
  rcases hc with rfl | ⟨k, rfl⟩
  · exact absurd (pub_eq_pub.1 h) (by decide)
  · exact pub_ne_S h.symm

theorem stC_ctr (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b ph c : Bytes},
    es[t]? = some (.st (.user (Fact.St_C id a b ph c))) → Ctr c := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph c ht
  rcases stC_prod hes ht with ⟨-, -, -, -, -, -, hc, -⟩ | ⟨e, ri, u, a0, b0, ph0, c0, -, -, hu, hue, rfl, hk⟩
  · exact .inl hc
  · rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, hc⟩ | ⟨-, -, rfl⟩
    · exact ih u (by omega) hu
    · exact .inr ⟨_, hc⟩
    · exact ih u (by omega) hu

theorem stW_ctr (hes : ReachableE rules es) (hEq : Eq_testing (build es)) : ∀ t : Nat, ∀ {id a b ph c : Bytes},
    es[t]? = some (.st (.user (Fact.St_W id a b ph c))) → Ctr c := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph c ht
  rcases stW_prod hes hEq ht with ⟨-, -, -, -, -, -, hc, -⟩ | ⟨e, ri, u, a0, b0, ph0, c0, -, -, hu, hue, rfl, hk⟩
  · exact .inl hc
  · rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, hc⟩
    · exact ih u (by omega) hu
    · exact .inr ⟨_, hc⟩

theorem rootC (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b ph c : Bytes},
    es[t]? = some (.st (.user (Fact.St_C id a b ph c))) →
    ∃ p σ hs, StepAt rules es p BindState_C σ hs ∧ id = freshValue (p.length + 0) 32 ∧ p.length + 2 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph c ht
  rcases stC_prod hes ht with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, c0, -, -, hu, hue, rfl, -⟩
  · exact ⟨p, σ, hs, hst, hid, Nat.le_refl _⟩
  · obtain ⟨p, σ, hs, hst, hid, hle⟩ := ih u (by omega) hu
    exact ⟨p, σ, hs, hst, hid, by omega⟩

theorem rootW (hes : ReachableE rules es) (hEq : Eq_testing (build es)) : ∀ t : Nat, ∀ {id a b ph c : Bytes},
    es[t]? = some (.st (.user (Fact.St_W id a b ph c))) →
    ∃ p σ hs, StepAt rules es p BindState_W σ hs ∧ id = freshValue (p.length + 0) 32 ∧ p.length + 2 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph c ht
  rcases stW_prod hes hEq ht with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, c0, -, -, hu, hue, rfl, -⟩
  · exact ⟨p, σ, hs, hst, hid, Nat.le_refl _⟩
  · obtain ⟨p, σ, hs, hst, hid, hle⟩ := ih u (by omega) hu
    exact ⟨p, σ, hs, hst, hid, by omega⟩

theorem no_overlapC (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_C id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_C id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ ri.linear[0]? = some t1 ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stC_prod hes ht2 with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, c0, he, hlu, hu, hue, rfl, -⟩
  · obtain ⟨p', σ', hs', hst', hid', hle⟩ := rootC hes t1 ht1
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hlu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hu ht1
      have := (hl _ _ 0 0 _ _ _ hc he huc hlu).1
      omega

theorem no_overlapW (hes : ReachableE rules es) (hl : LinearE es) (hEq : Eq_testing (build es)) : ∀ t2 : Nat,
    ∀ {t1 : Nat} {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_W id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_W id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ ri.linear[0]? = some t1 ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stW_prod hes hEq ht2 with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, c0, he, hlu, hu, hue, rfl, -⟩
  · obtain ⟨p', σ', hs', hst', hid', hle⟩ := rootW hes hEq t1 ht1
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hlu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hu ht1
      have := (hl _ _ 0 0 _ _ _ hc he huc hlu).1
      omega

/-- A stored `St_C(…, <'m4', nc, nw, inj>, …)`: from the `C_1` step with the fresh value `inj`. -/
theorem st_c_m4 (hes : ReachableE rules es) {t : Nat} {id ka kb nc nw inj c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_C id ka kb ⟪pub "m4", nc, nw, inj⟫ c)))) :
    ∃ p σ hs, StepAt rules es p C_1 σ hs ∧ inj = freshValue (p.length + 0) 32 ∧ t = p.length + C_1.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  all_goals simp only [BindState_C, C_0, C_1, C_2, List.length_cons, List.length_nil] at hk hf
  all_goals match k, hk with
    | 0, _ => first
      | (simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
         exact (pub_ne_tup hf.2.2.2.1).elim)
      | (simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
         have e := tuple_inj sig_known rfl (by simp) hf.2.2.2.1
         simp only [List.cons.injEq, and_true, true_and] at e
         exact ⟨pre, σ, hs, hstep, by (rw [← e.2.2]; try dsimp only [C_1.inj, C_1.m1, C_1.m2, C_1.m3, C_1.pkA, C_2.injc, C_2.m4]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩)
      | (simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
         exact absurd (pub_eq_pub.1 (tup_head hf.2.2.2.1)) (by decide))

/-- A stored `St_W(…, <'m3', nc, nw>, …)`: from the `W_0` step with the fresh value `nw`. -/
theorem st_w_m3 (hes : ReachableE rules es) {t : Nat} {id ka kb nc nw c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_W id ka kb ⟪pub "m3", nc, nw⟫ c)))) :
    ∃ p σ hs, StepAt rules es p W_0 σ hs ∧ nw = freshValue (p.length + 0) 32 ∧ t = p.length + W_0.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  all_goals simp only [BindState_W, W_0, W_session, List.length_cons, List.length_nil] at hk hf
  all_goals match k, hk with
    | 0, _ => first
      | (simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
         exact (pub_ne_tup hf.2.2.2.1).elim)
      | (simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
         have e := tuple_inj sig_known rfl (by simp) hf.2.2.2.1
         simp only [List.cons.injEq, and_true, true_and] at e
         exact ⟨pre, σ, hs, hstep, by (rw [← e.2]; try dsimp only [W_0.m1, W_0.m2, W_0.nw, W_0.pkB]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩)

/-- Client and server sessions have different identifiers. -/
theorem c_ne_w (hes : ReachableE rules es) {t1 t2 : Nat} {id a b c d a' b' c' d' : Bytes}
    (h1 : es[t1]? = some (.st (.user (Fact.St_C id a b c d))))
    (h2 : es[t2]? = some (.st (.user (Fact.St_W id a' b' c' d')))) : False := by
  obtain ⟨p1, σ1, hs1, hst1, he1⟩ := st_c_id hes h1
  obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_w_id hes h2
  exact hst1.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide) (he1.symm.trans he2)

/-- The steps that log `Injectivity(id, a, b)` and consume a state. -/
def Cons (es : List (Entry Fact Action)) (e u : Nat) (id a b : Bytes) : Prop :=
  (∃ x y cc, es[u]? = some (.st (.user (Fact.St_C id x y (pub "m0") cc))) ∧ a = cc ∧
      (∃ pre σ hs, StepAt rules es pre C_0 σ hs ∧ e = pre.length + 1 ∧ b = freshValue (pre.length + 0) 32) ∧
      es[e + 1]? = some (.st (.user (Fact.St_C id x y ⟪pub "m2", b⟫ cc)))) ∨
  (∃ x y nc cc, es[u]? = some (.st (.user (Fact.St_C id x y ⟪pub "m2", nc⟫ cc))) ∧ a = nc ∧
      (∃ pre σ hs, StepAt rules es pre C_1 σ hs ∧ e = pre.length + 1 ∧ b = freshValue (pre.length + 0) 32) ∧
      ∃ nw, es[e + 1]? = some (.st (.user (Fact.St_C id x y ⟪pub "m4", nc, nw, b⟫ S(cc))))) ∨
  (∃ x y nc nw inj scc, es[u]? = some (.st (.user (Fact.St_C id x y ⟪pub "m4", nc, nw, inj⟫ scc))) ∧
      a = inj ∧ b = scc ∧ es[e + 1]? = some (.st (.user (Fact.St_C id x y (pub "m0") scc)))) ∨
  (∃ x y cw, es[u]? = some (.st (.user (Fact.St_W id x y (pub "m1") cw))) ∧ a = cw ∧
      (∃ pre σ hs, StepAt rules es pre W_0 σ hs ∧ e = pre.length + 1 ∧ b = freshValue (pre.length + 0) 32) ∧
      ∃ nc, es[e + 1]? = some (.st (.user (Fact.St_W id x y ⟪pub "m3", nc, b⟫ cw)))) ∨
  (∃ x y nc nw cw, es[u]? = some (.st (.user (Fact.St_W id x y ⟪pub "m3", nc, nw⟫ cw))) ∧ a = nw ∧
      b = S(cw) ∧ es[e + 1]? = some (.st (.user (Fact.St_W id x y (pub "m1") S(cw))))) ∨
  (∃ x y nc nw cw scc, es[u]? = some (.st (.user (Fact.St_W id x y ⟪pub "m3", nc, nw⟫ cw))) ∧ a = nw ∧
      b = S(cw) ∧ es[e + 1]? = some (.st (.user (Fact.Remediate_W id x y (pub "m1") scc))))

/-- The steps that log `Injectivity(id, a, b)`: the first steps of the sessions, or a step that
    consumes a state. -/
def Shape (es : List (Entry Fact Action)) (e : Nat) (id a b : Bytes) : Prop :=
  (∃ pre σ hs, StepAt rules es pre BindState_C σ hs ∧ e = pre.length + 1 ∧ id = freshValue (pre.length + 0) 32 ∧
      a = pub "nonce" ∧ b = pub "0" ∧ ∃ x y, es[e + 1]? = some (.st (.user (Fact.St_C id x y (pub "m0") (pub "0"))))) ∨
  (∃ pre σ hs, StepAt rules es pre BindState_W σ hs ∧ e = pre.length + 1 ∧ id = freshValue (pre.length + 0) 32 ∧
      a = pub "nonce" ∧ b = pub "0" ∧ ∃ x y, es[e + 1]? = some (.st (.user (Fact.St_W id x y (pub "m1") (pub "0"))))) ∨
  (∃ ri u, es[e]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ u < e ∧ Cons es e u id a b)

theorem inj_step (hes : ReachableE rules es) (hEq : Eq_testing (build es)) {e : Nat} {id a b : Bytes}
    (h : ActionAt (build es) e (LAction.user (Action.Injectivity id a b))) : Shape es e id a b := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es e _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, -, hm⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_C, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact .inl ⟨pre, σ, hs, hstep, rfl, by (try dsimp only [BindState_C.id]; rw [freshVec_get _ _ 0 (by decide)]), rfl, rfl, _, _,
      hstep.conc 0 (by simp [BindState_C])⟩
  · simp only [BindState_W, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact .inr (.inl ⟨pre, σ, hs, hstep, rfl, by (try dsimp only [BindState_W.id]; rw [freshVec_get _ _ 0 (by decide)]), rfl, rfl, _, _,
      hstep.conc 0 (by simp [BindState_W])⟩)
  · simp only [C_0, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact .inr (.inr ⟨_, u, hstep.event, hlu, by simp only [C_0]; omega, .inl ⟨_, _, _, hu, rfl,
      ⟨pre, σ, hs, hstep, rfl, by (try dsimp only [C_0.m1, C_0.nc]; rw [freshVec_get _ _ 0 (by decide)])⟩, hstep.conc 0 (by simp [C_0])⟩⟩)
  · simp only [W_0, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact .inr (.inr ⟨_, u, hstep.event, hlu, by simp only [W_0]; omega, .inr (.inr (.inr (.inl ⟨_, _, _, hu, rfl,
      ⟨pre, σ, hs, hstep, rfl, by (try dsimp only [W_0.m1, W_0.m2, W_0.nw, W_0.pkB]; rw [freshVec_get _ _ 0 (by decide)])⟩, _, hstep.conc 0 (by simp [W_0])⟩)))⟩)
  · simp only [C_1, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact .inr (.inr ⟨_, u, hstep.event, hlu, by simp only [C_1]; omega, .inr (.inl ⟨_, _, _, _, hu, rfl,
      ⟨pre, σ, hs, hstep, rfl, by (try dsimp only [C_1.inj, C_1.m1, C_1.m2, C_1.m3, C_1.pkA]; rw [freshVec_get _ _ 0 (by decide)])⟩, _, hstep.conc 0 (by simp [C_1])⟩)⟩)
  · simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact .inr (.inr ⟨_, u, hstep.event, hlu, by simp only [W_detect]; omega, .inr (.inr (.inr (.inr (.inr
      ⟨_, _, _, _, _, _, hu, rfl, rfl, hstep.conc 0 (by simp [W_detect])⟩))))⟩)
  · simp only [W_session, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    have heq := hEq _ _ _ (act_of_step hstep (a := Action.Eq σ.scc S(σ.cw)) (by simp [W_session]))
    have hc := hstep.conc 0 (by simp [W_session])
    simp only [W_session, List.getElem_cons_zero] at hc
    rw [heq] at hc
    exact .inr (.inr ⟨_, u, hstep.event, hlu, by simp only [W_session]; omega, .inr (.inr (.inr (.inr (.inl
      ⟨_, _, _, _, _, hu, rfl, rfl, hc⟩))))⟩)
  · simp only [C_2, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact .inr (.inr ⟨_, u, hstep.event, hlu, by simp only [C_2]; omega, .inr (.inr (.inl ⟨_, _, _, _, _, _, hu, rfl, rfl,
      hstep.conc 0 (by simp [C_2])⟩))⟩)

theorem cons_side {e u : Nat} {id a b : Bytes} (h : Cons es e u id a b) :
    (∃ x y p c, es[u]? = some (.st (.user (Fact.St_C id x y p c)))) ∨
      (∃ x y p c, es[u]? = some (.st (.user (Fact.St_W id x y p c)))) := by
  rcases h with ⟨_, _, _, hu, -⟩ | ⟨_, _, _, _, hu, -⟩ | ⟨_, _, _, _, _, _, hu, -⟩ | ⟨_, _, _, hu, -⟩ |
    ⟨_, _, _, _, _, hu, -⟩ | ⟨_, _, _, _, _, _, hu, -⟩
  · exact .inl ⟨_, _, _, _, hu⟩
  · exact .inl ⟨_, _, _, _, hu⟩
  · exact .inl ⟨_, _, _, _, hu⟩
  · exact .inr ⟨_, _, _, _, hu⟩
  · exact .inr ⟨_, _, _, _, hu⟩
  · exact .inr ⟨_, _, _, _, hu⟩

/-- No step outputs `'nonce'`, the input of the sessions' first steps. -/
theorem out_ne_nonce (hes : ReachableE rules es) {i : Nat} {id n1 n2 : Bytes} (si : Shape es i id n1 n2)
    (h : n2 = pub "nonce") : False := by
  rcases si with ⟨_, _, _, _, _, _, _, hb, -⟩ | ⟨_, _, _, _, _, _, _, hb, -⟩ | ⟨_, ui, _, _, _, hc⟩
  · exact absurd (pub_eq_pub.1 (hb.symm.trans h)) (by decide)
  · exact absurd (pub_eq_pub.1 (hb.symm.trans h)) (by decide)
  · rcases hc with ⟨_, _, _, _, _, ⟨_, _, _, _, _, hb⟩, -⟩ | ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, hb⟩, -⟩ |
      ⟨_, _, _, _, _, _, hu, _, hb, -⟩ | ⟨_, _, _, _, _, ⟨_, _, _, _, _, hb⟩, -⟩ | ⟨_, _, _, _, _, _, _, hb, -⟩ |
      ⟨_, _, _, _, _, _, _, _, hb, -⟩
    · exact fresh_ne_pub (hb.symm.trans h)
    · exact fresh_ne_pub (hb.symm.trans h)
    · exact ctr_ne_nonce (stC_ctr hes _ hu) (hb.symm.trans h)
    · exact fresh_ne_pub (hb.symm.trans h)
    · exact pub_ne_S (h.symm.trans hb)
    · exact pub_ne_S (h.symm.trans hb)

/-- **The step whose input is a step's output consumes the state that step stores.** -/
theorem succ_state (hes : ReachableE rules es) (hl : LinearE es) (hEq : Eq_testing (build es))
    {i j uj : Nat} {id n1 n2 n3 : Bytes} (si : Shape es i id n1 n2) (hcj : Cons es j uj id n2 n3) :
    uj = i + 1 ∧ ((∃ x y p c, es[i + 1]? = some (.st (.user (Fact.St_C id x y p c)))) ∨
      (∃ x y p c, es[i + 1]? = some (.st (.user (Fact.St_W id x y p c))))) := by
  have n0 : C_0.nFresh = 1 := rfl
  have n1' : C_1.nFresh = 1 := rfl
  have n2' : W_0.nFresh = 1 := rfl
  rcases si with ⟨prei, σi, hsi, hsti, rfl, hid, -, hb, xi, yi, hc⟩ | ⟨prei, σi, hsi, hsti, rfl, hid, -, hb, xi, yi, hc⟩ |
    ⟨ri, ui, hei, hli, huie, hci⟩
  · -- `BindState_C`
    rcases hcj with ⟨xj, yj, ccj, huj, haj, -, -⟩ | ⟨xj, yj, ncj, ccj, huj, haj, -, -⟩ |
      ⟨xj, yj, ncj, nwj, injj, sccj, huj, haj, -, -⟩ | ⟨xj, yj, cwj, huj, haj, -, -⟩ |
      ⟨xj, yj, ncj, nwj, cwj, huj, haj, -, -⟩ | ⟨xj, yj, ncj, nwj, cwj, sccj, huj, haj, -, -⟩
    · rw [show ccj = pub "0" from haj.symm.trans hb] at huj
      exact ⟨stC_unique hes hl uj huj hc (.inl ⟨rfl, rfl⟩), .inl ⟨_, _, _, _, hc⟩⟩
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_c_m2 hes huj
      exact (fresh_ne_pub (hn.symm.trans (haj.symm.trans hb))).elim
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_c_m4 hes huj
      exact (fresh_ne_pub (hn.symm.trans (haj.symm.trans hb))).elim
    all_goals
      obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_w_id hes huj
      exact (hsti.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide) (hid.symm.trans he2)).elim
  · -- `BindState_W`
    rcases hcj with ⟨xj, yj, ccj, huj, haj, -, -⟩ | ⟨xj, yj, ncj, ccj, huj, haj, -, -⟩ |
      ⟨xj, yj, ncj, nwj, injj, sccj, huj, haj, -, -⟩ | ⟨xj, yj, cwj, huj, haj, -, -⟩ |
      ⟨xj, yj, ncj, nwj, cwj, huj, haj, -, -⟩ | ⟨xj, yj, ncj, nwj, cwj, sccj, huj, haj, -, -⟩
    rotate_left 3
    · rw [show cwj = pub "0" from haj.symm.trans hb] at huj
      exact ⟨stW_unique hes hl hEq uj huj hc (.inl ⟨rfl, rfl⟩), .inr ⟨_, _, _, _, hc⟩⟩
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_w_m3 hes huj
      exact (fresh_ne_pub (hn.symm.trans (haj.symm.trans hb))).elim
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_w_m3 hes huj
      exact (fresh_ne_pub (hn.symm.trans (haj.symm.trans hb))).elim
    all_goals
      obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_c_id hes huj
      exact (hsti.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide) (hid.symm.trans he2)).elim
  · rcases hci with ⟨xi, yi, cci, hui, -, ⟨prei, σi, hsi, hsti, rfl, hb⟩, hc⟩ |
      ⟨xi, yi, nci, cci, hui, -, ⟨prei, σi, hsi, hsti, rfl, hb⟩, nwi, hc⟩ |
      ⟨xi, yi, nci, nwi, inji, scci, hui, -, hb, hc⟩ | ⟨xi, yi, cwi, hui, -, ⟨prei, σi, hsi, hsti, rfl, hb⟩, nci, hc⟩ |
      ⟨xi, yi, nci, nwi, cwi, hui, -, hb, hc⟩ | ⟨xi, yi, nci, nwi, cwi, scci, hui, -, hb, hc⟩ <;>
    rcases hcj with ⟨xj, yj, ccj, huj, haj, -, -⟩ | ⟨xj, yj, ncj, ccj, huj, haj, -, -⟩ |
      ⟨xj, yj, ncj, nwj, injj, sccj, huj, haj, -, -⟩ | ⟨xj, yj, cwj, huj, haj, -, -⟩ |
      ⟨xj, yj, ncj, nwj, cwj, huj, haj, -, -⟩ | ⟨xj, yj, ncj, nwj, cwj, sccj, huj, haj, -, -⟩
    -- `C_0`: its output is its fresh nonce
    · exact (ctr_ne_fresh (stC_ctr hes uj huj) (haj.symm.trans hb)).elim
    · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := st_c_m2 hes huj
      obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
      exact ⟨by omega, .inl ⟨_, _, _, _, hc⟩⟩
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_c_m4 hes huj
      exact (hsti.fresh_ne rule_names_nodup hstp (by decide) (by decide) (by decide) (hb.symm.trans (haj.trans hn))).elim
    · exact (c_ne_w hes hui huj).elim
    · exact (c_ne_w hes hui huj).elim
    · exact (c_ne_w hes hui huj).elim
    -- `C_1`: its output is its fresh value
    · exact (ctr_ne_fresh (stC_ctr hes uj huj) (haj.symm.trans hb)).elim
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_c_m2 hes huj
      exact (hsti.fresh_ne rule_names_nodup hstp (by decide) (by decide) (by decide) (hb.symm.trans (haj.trans hn))).elim
    · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := st_c_m4 hes huj
      obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
      exact ⟨by omega, .inl ⟨_, _, _, _, hc⟩⟩
    · exact (c_ne_w hes hui huj).elim
    · exact (c_ne_w hes hui huj).elim
    · exact (c_ne_w hes hui huj).elim
    -- `C_2`: its output is its counter
    · rw [show ccj = scci from haj.symm.trans hb] at huj
      exact ⟨stC_unique hes hl uj huj hc (.inl ⟨rfl, rfl⟩), .inl ⟨_, _, _, _, hc⟩⟩
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_c_m2 hes huj
      exact (ctr_ne_fresh (stC_ctr hes ui hui) (hb.symm.trans (haj.trans hn))).elim
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_c_m4 hes huj
      exact (ctr_ne_fresh (stC_ctr hes ui hui) (hb.symm.trans (haj.trans hn))).elim
    · exact (c_ne_w hes hui huj).elim
    · exact (c_ne_w hes hui huj).elim
    · exact (c_ne_w hes hui huj).elim
    -- `W_0`: its output is its fresh nonce
    · exact (c_ne_w hes huj hui).elim
    · exact (c_ne_w hes huj hui).elim
    · exact (c_ne_w hes huj hui).elim
    · exact (ctr_ne_fresh (stW_ctr hes hEq uj huj) (haj.symm.trans hb)).elim
    · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := st_w_m3 hes huj
      obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
      exact ⟨by omega, .inr ⟨_, _, _, _, hc⟩⟩
    · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := st_w_m3 hes huj
      obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
      exact ⟨by omega, .inr ⟨_, _, _, _, hc⟩⟩
    -- `W_session`: its output is the next counter
    · exact (c_ne_w hes huj hui).elim
    · exact (c_ne_w hes huj hui).elim
    · exact (c_ne_w hes huj hui).elim
    · rw [show cwj = S(cwi) from haj.symm.trans hb] at huj
      exact ⟨stW_unique hes hl hEq uj huj hc (.inl ⟨rfl, rfl⟩), .inr ⟨_, _, _, _, hc⟩⟩
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_w_m3 hes huj
      exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_w_m3 hes huj
      exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
    -- `W_detect`: no step consumes a state after it
    · exact (c_ne_w hes huj hui).elim
    · exact (c_ne_w hes huj hui).elim
    · exact (c_ne_w hes huj hui).elim
    · rw [show cwj = S(cwi) from haj.symm.trans hb] at huj
      rcases stW_prod hes hEq huj with ⟨-, -, -, -, -, -, hc0, -⟩ | ⟨e', ri', u', a0, b0, ph0, c0, he', hlu', hu', -, hje, hk⟩
      · exact (pub_ne_S hc0.symm).elim
      · rcases hk with ⟨-, h3, -⟩ | ⟨h3, -, hc1⟩
        · exact (W1_W3 rfl h3).elim
        · obtain rfl := S_inj hc1
          have := stW_unique hes hl hEq u' hu' hui (.inr ⟨h3, ⟨_, _, rfl⟩⟩)
          subst this
          have := (hl _ _ 0 0 _ _ _ he' hei hlu' hli).1
          subst this
          rw [← hje, huj] at hc
          simp at hc
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_w_m3 hes huj
      exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
    · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := st_w_m3 hes huj
      exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim

/-- A session's first step comes before all its other steps. -/
theorem root_before (hes : ReachableE rules es) (hEq : Eq_testing (build es)) {i : Nat} {id n1 n2 : Bytes}
    (si : Shape es i id n1 n2) {r : Rule Fact Action} {pk : List (Entry Fact Action)} {σk : r.Vars} {hsk : List Nat}
    (hstk : StepAt rules es pk r σk hsk) (hn : 0 < r.nFresh) (hid : id = freshValue (pk.length + 0) 32) :
    pk.length + 1 ≤ i := by
  rcases si with ⟨prei, σi, hsi, hsti, rfl, hidi, -⟩ | ⟨prei, σi, hsi, hsti, rfl, hidi, -⟩ | ⟨ri, ui, hei, hli, huie, hci⟩
  · obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstk (by decide) hn (hidi.symm.trans hid)
    omega
  · obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstk (by decide) hn (hidi.symm.trans hid)
    omega
  · rcases cons_side hci with ⟨x, y, p, c, hu⟩ | ⟨x, y, p, c, hu⟩
    · obtain ⟨p', σ', hs', hst', hid', hle⟩ := rootC hes ui hu
      obtain ⟨hp, -, -⟩ := hst'.fresh_unique rule_names_nodup hstk (by decide) hn (hid'.symm.trans hid)
      omega
    · obtain ⟨p', σ', hs', hst', hid', hle⟩ := rootW hes hEq ui hu
      obtain ⟨hp, -, -⟩ := hst'.fresh_unique rule_names_nodup hstk (by decide) hn (hid'.symm.trans hid)
      omega

end

theorem injectivity_proof : injectivity := by
  intro tr h hlin hres id n1 n2 n3 i j on1 on2 k ⟨hi, hj, hk, hkj⟩ hik
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  have hEq : Eq_testing (build es) := hres.1
  have si := inj_step hes hEq hi
  obtain ⟨rj, uj, hej, hlj, huje, hcj⟩ : ∃ rj uj, es[j]? = some (.ev rj) ∧ rj.linear[0]? = some uj ∧ uj < j ∧
      Cons es j uj id n2 n3 := by
    rcases inj_step hes hEq hj with ⟨_, _, _, _, _, _, ha, -⟩ | ⟨_, _, _, _, _, _, ha, -⟩ | h
    · exact (out_ne_nonce hes si ha).elim
    · exact (out_ne_nonce hes si ha).elim
    · exact h
  obtain ⟨rfl, hkind⟩ := succ_state hes hl hEq si hcj
  rcases inj_step hes hEq hk with ⟨pk, σk, hsk, hstk, rfl, hidk, -⟩ | ⟨pk, σk, hsk, hstk, rfl, hidk, -⟩ |
    ⟨rk, uk, hek, hlk, huke, hck⟩
  · have := root_before hes hEq si hstk (by decide) hidk
    omega
  · have := root_before hes hEq si hstk (by decide) hidk
    omega
  · rcases hkind with ⟨x, y, p, c, hI⟩ | ⟨x, y, p, c, hR⟩ <;>
      rcases cons_side hck with ⟨x', y', p', c', hkI⟩ | ⟨x', y', p', c', hkR⟩
    · rcases Nat.lt_trichotomy uk (i + 1) with h1 | rfl | h1
      · obtain ⟨c0, r0, hc0, hl0, hc0i⟩ := no_overlapC hes hl (i + 1) h1 hkI hI
        have := (hl _ _ 0 0 _ _ _ hc0 hek hl0 hlk).1
        omega
      · have := (hl _ _ 0 0 _ _ _ hek hej hlk hlj).1
        omega
      · obtain ⟨c0, r0, hc0, hl0, hc0k⟩ := no_overlapC hes hl uk h1 hI hkI
        have := (hl _ _ 0 0 _ _ _ hc0 hej hl0 hlj).1
        omega
    · exact c_ne_w hes hI hkR
    · exact c_ne_w hes hkI hR
    · rcases Nat.lt_trichotomy uk (i + 1) with h1 | rfl | h1
      · obtain ⟨c0, r0, hc0, hl0, hc0i⟩ := no_overlapW hes hl hEq (i + 1) h1 hkR hR
        have := (hl _ _ 0 0 _ _ _ hc0 hek hl0 hlk).1
        omega
      · have := (hl _ _ 0 0 _ _ _ hek hej hlk hlj).1
        omega
      · obtain ⟨c0, r0, hc0, hl0, hc0k⟩ := no_overlapW hes hl hEq uk h1 hR hkR
        have := (hl _ _ 0 0 _ _ _ hc0 hej hl0 hlj).1
        omega

end Keyless_SSL_Modified
