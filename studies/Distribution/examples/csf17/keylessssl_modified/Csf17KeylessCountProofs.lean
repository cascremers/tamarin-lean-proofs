/-
  Design document §16 (D70): `count_unique` of `examples/csf17/keylessssl-modified.spthy`, without
  hypotheses.

  As for `counter-protocol` (`CounterProtocolCountProofs.lean`): the client's states `St_C(id, …)`
  go through the phases `'m0'`, `<'m2', …>`, `<'m4', …>` (the counter becomes `S(cc)` at `C_1`), and
  the server's `St_W(id, …)` through `'m1'` and `<'m3', …>`; `W_session` stores the counter `scc`,
  which the restriction `Eq_testing` makes `S(cw)`. States of one `id` with the same kind of phase and
  the same counter are one fact, and each step that logs `Counter(id, c)` consumes such a state or is
  the binding step of the fresh `id` with `c = '0'`.
-/
import Distribution.examples.csf17.keylessssl_modified.Theory
import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessProofs

open DY Tamarin
open Tamarin.Notation

namespace Keyless_SSL_Modified

theorem S_node (x : Bytes) : S(x) = node "S" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem S_inj {x y : Bytes} (h : S(x) = S(y)) : x = y := by
  rw [S_node, S_node] at h; simpa using (node_inj h).2

theorem pub_ne_S {s : String} {x : Bytes} (h : pub s = S(x)) : False := by
  rw [S_node] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem pub_ne_tup {s : String} {a b : Bytes} {r : List Bytes} (h : pub s = tuple sig (a :: b :: r)) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem fresh_ne_pair {n : Nat} {a b : Bytes} (h : freshValue n 32 = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isFresh_freshValue n
  rw [h] at this
  simp [isFresh, bytes_disjoint.rnd_node] at this

theorem tup_head {a b a' b' : Bytes} {r r' : List Bytes} (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) :
    a = a' := by
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h
  have := (node_inj h).2
  simp only [List.cons.injEq] at this
  exact this.1

theorem tag_ne {s s' : String} {a a' : Bytes} {r r' : List Bytes} (hs : s ≠ s')
    (h : tuple sig (pub s :: a :: r) = tuple sig (pub s' :: a' :: r')) : False := hs (pub_eq_pub.1 (tup_head h))

theorem pair2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- The kinds of client phases. -/
def C0 (ph : Bytes) : Prop := ph = pub "m0"
def C2 (ph : Bytes) : Prop := ∃ n, ph = ⟪pub "m2", n⟫
def C4 (ph : Bytes) : Prop := ∃ n w j, ph = ⟪pub "m4", n, w, j⟫
def SameC (ph ph' : Bytes) : Prop := (C0 ph ∧ C0 ph') ∨ (C2 ph ∧ C2 ph') ∨ (C4 ph ∧ C4 ph')

/-- The kinds of server phases. -/
def W1 (ph : Bytes) : Prop := ph = pub "m1"
def W3 (ph : Bytes) : Prop := ∃ n w, ph = ⟪pub "m3", n, w⟫
def SameW (ph ph' : Bytes) : Prop := (W1 ph ∧ W1 ph') ∨ (W3 ph ∧ W3 ph')

theorem C0_C2 {ph : Bytes} (h0 : C0 ph) (h2 : C2 ph) : False := by
  obtain ⟨n, hn⟩ := h2; rw [h0] at hn; exact pub_ne_tup hn
theorem C0_C4 {ph : Bytes} (h0 : C0 ph) (h4 : C4 ph) : False := by
  obtain ⟨n, w, j, hn⟩ := h4; rw [h0] at hn; exact pub_ne_tup hn
theorem C2_C4 {ph : Bytes} (h2 : C2 ph) (h4 : C4 ph) : False := by
  obtain ⟨n, hn⟩ := h2; obtain ⟨n', w, j, hn'⟩ := h4; rw [hn] at hn'; exact tag_ne (by decide) hn'
theorem sameC_iff {ph ph' : Bytes} (h : SameC ph ph') : (C0 ph ↔ C0 ph') ∧ (C2 ph ↔ C2 ph') ∧ (C4 ph ↔ C4 ph') := by
  rcases h with ⟨h0, h0'⟩ | ⟨h2, h2'⟩ | ⟨h4, h4'⟩
  · exact ⟨⟨fun _ => h0', fun _ => h0⟩, ⟨fun h => (C0_C2 h0 h).elim, fun h => (C0_C2 h0' h).elim⟩,
      ⟨fun h => (C0_C4 h0 h).elim, fun h => (C0_C4 h0' h).elim⟩⟩
  · exact ⟨⟨fun h => (C0_C2 h h2).elim, fun h => (C0_C2 h h2').elim⟩, ⟨fun _ => h2', fun _ => h2⟩,
      ⟨fun h => (C2_C4 h2 h).elim, fun h => (C2_C4 h2' h).elim⟩⟩
  · exact ⟨⟨fun h => (C0_C4 h h4).elim, fun h => (C0_C4 h h4').elim⟩,
      ⟨fun h => (C2_C4 h h4).elim, fun h => (C2_C4 h h4').elim⟩, ⟨fun _ => h4', fun _ => h4⟩⟩

theorem W1_W3 {ph : Bytes} (h1 : W1 ph) (h3 : W3 ph) : False := by
  obtain ⟨n, w, hn⟩ := h3; rw [h1] at hn; exact pub_ne_tup hn

theorem sameW_iff {ph ph' : Bytes} (h : SameW ph ph') : (W1 ph ↔ W1 ph') ∧ (W3 ph ↔ W3 ph') := by
  rcases h with ⟨h1, h1'⟩ | ⟨h3, h3'⟩
  · exact ⟨⟨fun _ => h1', fun _ => h1⟩, ⟨fun h => (W1_W3 h1 h).elim, fun h => (W1_W3 h1' h).elim⟩⟩
  · exact ⟨⟨fun h => (W1_W3 h h3).elim, fun h => (W1_W3 h h3').elim⟩, ⟨fun _ => h3', fun _ => h3⟩⟩

section

variable {es : List (Entry Fact Action)}

theorem first_lt {pre : List (Entry Fact Action)} {r : Rule Fact Action} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {f : Fact} {rest : List (Prem Fact)}
    (hps : r.prems σ (freshVec pre.length r.nFresh) = Prem.linear (LFact.user f) :: rest) :
    ∃ t, es[t]? = some (.st (.user f)) ∧ (r.instAt σ hs pre.length).linear[0]? = some t ∧ t < pre.length := by
  have hl : 0 < hs.length := by have := hstep.checks.1; rw [hps] at this; simp at this; omega
  match hs, hl with
  | h₀ :: hs', _ =>
    have hp := hstep.prem (Prem.linear (LFact.user f), h₀) (by rw [hps]; simp)
    exact ⟨h₀, hp.2, by simp [Rule.instAt, mkInstance, hps, Prem.isLinear], hp.1⟩

/-- A stored client state: from `BindState_C`, or from a step that consumed an earlier one. -/
theorem stC_prod (hes : ReachableE rules es) {t : Nat} {id a b ph c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_C id a b ph c)))) :
    (∃ (p : List (Entry Fact Action)) (σ : BindState_C.Vars) (hs : List Nat), StepAt rules es p BindState_C σ hs ∧
      id = freshValue (p.length + 0) 32 ∧ C0 ph ∧ c = pub "0" ∧ t = p.length + 2) ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (a0 b0 ph0 c0 : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_C id a0 b0 ph0 c0))) ∧ u < e ∧ t = e + 1 ∧
      ((C0 ph0 ∧ C2 ph ∧ c = c0) ∨ (C2 ph0 ∧ C4 ph ∧ c = S(c0)) ∨ (C4 ph0 ∧ C0 ph ∧ c = c0))) := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_C, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf.1]; try dsimp only [BindState_C.id]; rw [freshVec_get _ _ 0 (by decide)]), hf.2.2.2.1.symm,
        hf.2.2.2.2.symm, by simp [BindState_C]⟩
  · simp only [C_0, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + C_0.nFresh, _, u, σ.ltkA, σ.pkB, pub "m0", σ.cc, hstep.event, hlu, ?_, by omega,
        by simp [C_0], .inl ⟨rfl, ⟨_, hf.2.2.2.1.symm⟩, hf.2.2.2.2.symm⟩⟩
      rw [← hf.1]; exact hu
  · simp only [C_1, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + C_1.nFresh, _, u, σ.ltkA, σ.pkB, ⟪pub "m2", σ.nc⟫, σ.cc, hstep.event, hlu,
        ?_, by omega, by simp [C_1], .inr (.inl ⟨⟨_, rfl⟩, ⟨_, _, _, hf.2.2.2.1.symm⟩, hf.2.2.2.2.symm⟩)⟩
      rw [← hf.1]; exact hu
  · simp only [C_2, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + C_2.nFresh, _, u, σ.ltkA, σ.pkB, ⟪pub "m4", σ.nc, σ.nw, σ.inj⟫, σ.scc,
        hstep.event, hlu, ?_, by omega, by simp [C_2], .inr (.inr ⟨⟨_, _, _, rfl⟩, hf.2.2.2.1.symm, hf.2.2.2.2.symm⟩)⟩
      rw [← hf.1]; exact hu

/-- A client state in phase `<'m4', …>` holds a counter `S(…)`. -/
theorem stC4_S (hes : ReachableE rules es) {t : Nat} {id a b ph c : Bytes} (hph : C4 ph)
    (ht : es[t]? = some (.st (.user (Fact.St_C id a b ph c)))) : ∃ k, c = S(k) := by
  rcases stC_prod hes ht with ⟨_, _, _, _, _, h0, _, _⟩ | ⟨_, _, _, _, _, _, c0, _, _, _, _, _, hk⟩
  · exact (C0_C4 h0 hph).elim
  · rcases hk with ⟨_, h2, _⟩ | ⟨_, _, hc⟩ | ⟨_, h0, _⟩
    · exact (C2_C4 h2 hph).elim
    · exact ⟨c0, hc⟩
    · exact (C0_C4 h0 hph).elim

/-- A stored server state: from `BindState_W`, or from a step that consumed an earlier one. -/
theorem stW_prod (hes : ReachableE rules es) (hEq : Eq_testing (build es)) {t : Nat} {id a b ph c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_W id a b ph c)))) :
    (∃ (p : List (Entry Fact Action)) (σ : BindState_W.Vars) (hs : List Nat), StepAt rules es p BindState_W σ hs ∧
      id = freshValue (p.length + 0) 32 ∧ W1 ph ∧ c = pub "0" ∧ t = p.length + 2) ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (a0 b0 ph0 c0 : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_W id a0 b0 ph0 c0))) ∧ u < e ∧ t = e + 1 ∧
      ((W1 ph0 ∧ W3 ph ∧ c = c0) ∨ (W3 ph0 ∧ W1 ph ∧ c = S(c0)))) := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_W, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf.1]; try dsimp only [BindState_W.id]; rw [freshVec_get _ _ 0 (by decide)]), hf.2.2.2.1.symm,
        hf.2.2.2.2.symm, by simp [BindState_W]⟩
  · simp only [W_0, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + W_0.nFresh, _, u, σ.ltkB, σ.pkA, pub "m1", σ.cw, hstep.event, hlu, ?_, by omega,
        by simp [W_0], .inl ⟨rfl, ⟨_, _, hf.2.2.2.1.symm⟩, hf.2.2.2.2.symm⟩⟩
      rw [← hf.1]; exact hu
  · simp only [W_session, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      have heq := hEq _ _ _ (act_of_step hstep (a := Action.Eq σ.scc S(σ.cw)) (by simp [W_session]))
      refine .inr ⟨pre.length + W_session.nFresh, _, u, σ.ltkB, σ.pkA, ⟪pub "m3", σ.nc, σ.nw⟫, σ.cw,
        hstep.event, hlu, ?_, by simp [W_session]; omega, by simp [W_session],
        .inr ⟨⟨_, _, rfl⟩, hf.2.2.2.1.symm, hf.2.2.2.2.symm.trans heq⟩⟩
      rw [← hf.1]; exact hu

/-- A server state in phase `<'m3', …>` and a `'m1'` state from `W_session` hold counters; the
    initial state's counter is `'0'`. -/
theorem stC_unique (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {t' : Nat} {id a b ph c a' b' ph' : Bytes},
    es[t]? = some (.st (.user (Fact.St_C id a b ph c))) → es[t']? = some (.st (.user (Fact.St_C id a' b' ph' c))) →
    SameC ph ph' → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro t' id a b ph c a' b' ph' ht ht' hph
  rcases stC_prod hes ht with ⟨p, σ, hs, hst, hid, h0, hc, rfl⟩ |
      ⟨e, ri, u, a0, b0, ph0, c0, he, hlu, hu, hue, rfl, hk⟩ <;>
    rcases stC_prod hes ht' with ⟨p', σ', hs', hst', hid', h0', hc', rfl⟩ |
      ⟨e', ri', u', a0', b0', ph0', c0', he', hlu', hu', hue', rfl, hk'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · exfalso
    have h0'' : C0 ph' := by
      rcases hph with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (C0_C2 h0 h).elim
      · exact (C0_C4 h0 h).elim
    rcases hk' with ⟨_, h2, _⟩ | ⟨_, h4, _⟩ | ⟨h4, _, hcc⟩
    · exact C0_C2 h0'' h2
    · exact C0_C4 h0'' h4
    · obtain ⟨k, hk⟩ := stC4_S hes h4 hu'
      exact pub_ne_S (hc.symm.trans (hcc.trans hk))
  · exfalso
    have h0'' : C0 ph := by
      rcases hph with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (C0_C2 h0' h).elim
      · exact (C0_C4 h0' h).elim
    rcases hk with ⟨_, h2, _⟩ | ⟨_, h4, _⟩ | ⟨h4, _, hcc⟩
    · exact C0_C2 h0'' h2
    · exact C0_C4 h0'' h4
    · obtain ⟨k, hk⟩ := stC4_S hes h4 hu
      exact pub_ne_S (hc'.symm.trans (hcc.trans hk))
  · have huu : u = u' := by
      rcases hk with ⟨a0h, a2, hc⟩ | ⟨a2h, a4, hc⟩ | ⟨a4h, a0, hc⟩ <;>
        rcases hk' with ⟨b0h, b2, hc'⟩ | ⟨b2h, b4, hc'⟩ | ⟨b4h, b0, hc'⟩
      · exact ih u (by omega) hu (by rw [← hc, hc']; exact hu') (.inl ⟨a0h, b0h⟩)
      · exact (C2_C4 ((sameC_iff hph).2.1.1 a2) b4).elim
      · exact (C0_C2 b0 ((sameC_iff hph).2.1.1 a2)).elim
      · exact (C2_C4 b2 ((sameC_iff hph).2.2.1 a4)).elim
      · have := S_inj (hc.symm.trans hc')
        subst this
        exact ih u (by omega) hu hu' (.inr (.inl ⟨a2h, b2h⟩))
      · exact (C0_C4 b0 ((sameC_iff hph).2.2.1 a4)).elim
      · exact (C0_C2 ((sameC_iff hph).1.1 a0) b2).elim
      · exact (C0_C4 ((sameC_iff hph).1.1 a0) b4).elim
      · exact ih u (by omega) hu (by rw [← hc, hc']; exact hu') (.inr (.inr ⟨a4h, b4h⟩))
    subst huu
    have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
    omega


/-- **Server states of one `id` with the same kind of phase and the same counter are one fact**
    (in traces that satisfy `Eq_testing`). -/
theorem stW_unique (hes : ReachableE rules es) (hl : LinearE es) (hEq : Eq_testing (build es)) :
    ∀ t : Nat, ∀ {t' : Nat} {id a b ph c a' b' ph' : Bytes},
    es[t]? = some (.st (.user (Fact.St_W id a b ph c))) → es[t']? = some (.st (.user (Fact.St_W id a' b' ph' c))) →
    SameW ph ph' → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro t' id a b ph c a' b' ph' ht ht' hph
  rcases stW_prod hes hEq ht with ⟨p, σ, hs, hst, hid, h1, hc, rfl⟩ |
      ⟨e, ri, u, a0, b0, ph0, c0, he, hlu, hu, hue, rfl, hk⟩ <;>
    rcases stW_prod hes hEq ht' with ⟨p', σ', hs', hst', hid', h1', hc', rfl⟩ |
      ⟨e', ri', u', a0', b0', ph0', c0', he', hlu', hu', hue', rfl, hk'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · exfalso
    rcases hk' with ⟨_, b3, _⟩ | ⟨_, _, hcc⟩
    · exact W1_W3 ((sameW_iff hph).1.1 h1) b3
    · exact pub_ne_S (hc.symm.trans hcc)
  · exfalso
    rcases hk with ⟨_, a3, _⟩ | ⟨_, _, hcc⟩
    · exact W1_W3 ((sameW_iff hph).1.2 h1') a3
    · exact pub_ne_S (hc'.symm.trans hcc)
  · have huu : u = u' := by
      rcases hk with ⟨a1h, a3, hc⟩ | ⟨a3h, a1, hc⟩ <;> rcases hk' with ⟨b1h, b3, hc'⟩ | ⟨b3h, b1, hc'⟩
      · exact ih u (by omega) hu (by rw [← hc, hc']; exact hu') (.inl ⟨a1h, b1h⟩)
      · exact (W1_W3 b1 ((sameW_iff hph).2.1 a3)).elim
      · exact (W1_W3 ((sameW_iff hph).1.1 a1) b3).elim
      · have := S_inj (hc.symm.trans hc')
        subst this
        exact ih u (by omega) hu hu' (.inr ⟨a3h, b3h⟩)
    subst huu
    have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
    omega

/-- The kinds of steps that log `Counter(id, c)`. -/
def Kind (es : List (Entry Fact Action)) (t : Nat) (id c : Bytes) : Prop :=
  (∃ (q : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat), StepAt rules es q r σ hs ∧
    0 < r.nFresh ∧ id = freshValue (q.length + 0) 32 ∧ c = pub "0" ∧ t = q.length + r.nFresh) ∨
  (∃ (id0 : Bytes) (u : Nat) (ri : RuleInstance Action) (a b : Bytes), id = ⟪id0, pub "m1"⟫ ∧
    es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_W id0 a b (pub "m1") c)))) ∨
  (∃ (id0 cc : Bytes) (u : Nat) (ri : RuleInstance Action) (a b n : Bytes), id = ⟪id0, pub "m3"⟫ ∧
    c = S(cc) ∧ es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
    es[u]? = some (.st (.user (Fact.St_C id0 a b ⟪pub "m2", n⟫ cc)))) ∨
  (∃ (id0 cw : Bytes) (u : Nat) (ri : RuleInstance Action) (a b n w : Bytes), id = ⟪id0, pub "m4"⟫ ∧
    c = S(cw) ∧ es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
    es[u]? = some (.st (.user (Fact.St_W id0 a b ⟪pub "m3", n, w⟫ cw)))) ∨
  (∃ (id0 : Bytes) (u : Nat) (ri : RuleInstance Action) (a b n w j : Bytes), id = ⟪id0, pub "m4"⟫ ∧
    es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
    es[u]? = some (.st (.user (Fact.St_C id0 a b ⟪pub "m4", n, w, j⟫ c))))

theorem counter_kind (hes : ReachableE rules es) {t : Nat} {id c : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Counter id c))) : Kind es t id c := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es t _).1 h
  obtain ⟨pre, r, σ, hs, hst, rfl, rfl, hm⟩ := user_action_origin hes hri hmem
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_C, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq,
      false_or] at hm
    exact .inl ⟨pre, _, σ, hs, hst, by decide, by (rw [hm.1]; try dsimp only [BindState_C.id]; rw [freshVec_get _ _ 0 (by decide)]), hm.2, rfl⟩
  · simp only [BindState_W, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq,
      false_or] at hm
    exact .inl ⟨pre, _, σ, hs, hst, by decide, by (rw [hm.1]; try dsimp only [BindState_W.id]; rw [freshVec_get _ _ 0 (by decide)]), hm.2, rfl⟩
  · simp only [W_0, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inl ⟨σ.id, u, _, σ.ltkB, σ.pkA, hm.1, hst.event, hlu, by rw [hm.2]; exact hu⟩)
  · simp only [C_1, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inl ⟨σ.id, σ.cc, u, _, σ.ltkA, σ.pkB, σ.nc, hm.1, hm.2, hst.event, hlu, hu⟩))
  · simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inr (.inl ⟨σ.id, σ.cw, u, _, σ.ltkB, σ.pkA, σ.nc, σ.nw, hm.1, hm.2, hst.event, hlu, hu⟩)))
  · simp only [W_session, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inr (.inl ⟨σ.id, σ.cw, u, _, σ.ltkB, σ.pkA, σ.nc, σ.nw, hm.1, hm.2, hst.event, hlu, hu⟩)))
  · simp only [C_2, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inr (.inr ⟨σ.id, u, _, σ.ltkA, σ.pkB, σ.nc, σ.nw, σ.inj, hm.1, hst.event, hlu,
      by rw [hm.2]; exact hu⟩)))

theorem tag2_ne {id0 id1 : Bytes} {s s' : String} (hs : s ≠ s') (h : ⟪id0, pub s⟫ = ⟪id1, pub s'⟫) :
    False := hs (pub_eq_pub.1 (pair2_inj h).2)

/-- **Two steps that log the same `Counter(id, c)` are one step.** -/
theorem kind_unique (hes : ReachableE rules es) (hl : LinearE es) (hEq : Eq_testing (build es)) {t1 t2 : Nat}
    {id c : Bytes} (h1 : Kind es t1 id c) (h2 : Kind es t2 id c) : t1 = t2 := by
  rcases h1 with ⟨q, r, σ, hs, hst, hr, hid, hc, rfl⟩ | ⟨id0, u, ri, a, b, hid, he, hlu, hu⟩ |
      ⟨id0, cc, u, ri, a, b, n, hid, hc, he, hlu, hu⟩ | ⟨id0, cw, u, ri, a, b, n, w, hid, hc, he, hlu, hu⟩ |
      ⟨id0, u, ri, a, b, n, w, j, hid, he, hlu, hu⟩ <;>
    rcases h2 with ⟨q', r', σ', hs', hst', hr', hid', hc', rfl⟩ | ⟨id0', u', ri', a', b', hid', he', hlu', hu'⟩ |
      ⟨id0', cc', u', ri', a', b', n', hid', hc', he', hlu', hu'⟩ |
      ⟨id0', cw', u', ri', a', b', n', w', hid', hc', he', hlu', hu'⟩ |
      ⟨id0', u', ri', a', b', n', w', j', hid', he', hlu', hu'⟩
  all_goals first
    | (obtain ⟨hp, rfl, -⟩ := hst.fresh_unique rule_names_nodup hst' hr hr' (hid.symm.trans hid'); omega)
    | exact (fresh_ne_pair (hid.symm.trans hid')).elim
    | exact (fresh_ne_pair (hid'.symm.trans hid)).elim
    | exact (tag2_ne (by decide) (hid.symm.trans hid')).elim
    | skip
  -- `<id0, 'm1'>`
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    have := stW_unique hes hl hEq u hu hu' (.inl ⟨rfl, rfl⟩)
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  -- `<id0, 'm3'>`
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    have := S_inj (hc.symm.trans hc')
    subst this
    have := stC_unique hes hl u hu hu' (.inr (.inl ⟨⟨n, rfl⟩, ⟨n', rfl⟩⟩))
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  -- `<id0, 'm4'>`, server
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    have := S_inj (hc.symm.trans hc')
    subst this
    have := stW_unique hes hl hEq u hu hu' (.inr ⟨⟨n, w, rfl⟩, ⟨n', w', rfl⟩⟩)
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    obtain ⟨p1, σ1, hs1, hst1, he1⟩ := st_w_id hes hu
    obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_c_id hes hu'
    exact (hst1.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide) (he1.symm.trans he2)).elim
  -- `<id0, 'm4'>`, client
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    obtain ⟨p1, σ1, hs1, hst1, he1⟩ := st_c_id hes hu
    obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_w_id hes hu'
    exact (hst1.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide) (he1.symm.trans he2)).elim
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    have := stC_unique hes hl u hu hu' (.inr (.inr ⟨⟨n, w, j, rfl⟩, ⟨n', w', j', rfl⟩⟩))
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1

end

theorem count_unique_proof : count_unique := by
  rintro tr h hlin ⟨hEq, -⟩ id c i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  exact kind_unique hes hl hEq (counter_kind hes hi) (counter_kind hes hj)

end Keyless_SSL_Modified
