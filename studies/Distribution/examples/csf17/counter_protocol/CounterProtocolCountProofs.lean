/-
  Design document §16 (D70): `count_unique` of `examples/csf17/counter-protocol.spthy`, without
  hypotheses.

  The initiator's states `St_I(id, …, phase, ic)` form a chain from the `BindState_Init` step of
  the fresh `id`: `I_m0` turns phase `'m0'` into `<'m2', ni>` with the same counter, and `I_m2` turns
  `<'m2', ni>` into `'m0'` with the counter `S(ic)`. Two stored states of one `id` with the same kind
  of phase and the same counter are the same fact (induction on positions: their producers consumed
  states of the same kind and counter, and facts are linear); likewise for the responder. Every step
  that logs `Counter(id, c)` consumes such a state, determined by `id` and `c`, or is the step of the
  fresh `id` with `c = '0'`; the kinds of steps differ in `id` or `c`.
-/
import Distribution.examples.csf17.counter_protocol.Theory
import Distribution.examples.csf17.counter_protocol.CounterProtocolProofs

open DY Tamarin
open Tamarin.Notation

namespace counter_example.Proofs

open counter_example

theorem S_node (x : Bytes) : S(x) = node "S" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem S_inj {x y : Bytes} (h : S(x) = S(y)) : x = y := by
  rw [S_node, S_node] at h; simpa using (node_inj h).2

theorem pub_ne_S {s : String} {x : Bytes} (h : pub s = S(x)) : False := by
  rw [S_node] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem fresh_ne_pair {n : Nat} {a b : Bytes} (h : freshValue n 32 = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isFresh_freshValue n
  rw [h] at this
  simp [isFresh, bytes_disjoint.rnd_node] at this

theorem pair2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- Two phases of the same kind: `'m0'` (or `'m1'`), or `<'m2', …>`. -/
def SameI (ph ph' : Bytes) : Prop :=
  (ph = pub "m0" ∧ ph' = pub "m0") ∨ (∃ n n', ph = ⟪pub "m2", n⟫ ∧ ph' = ⟪pub "m2", n'⟫)

def SameR (ph ph' : Bytes) : Prop :=
  (ph = pub "m1" ∧ ph' = pub "m1") ∨
    (∃ n m n' m', ph = ⟪pub "m2", n, m⟫ ∧ ph' = ⟪pub "m2", n', m'⟫)

section

variable {es : List (Entry Fact Action)}

theorem ne_ev' {u p : Nat} {f : LFact Fact} {ri : RuleInstance Action} (hu : es[u]? = some (Entry.st f))
    (hp : es[p]? = some (Entry.ev ri)) : u ≠ p := by
  intro h; rw [h, hp] at hu; cases hu

theorem first_lt {pre : List (Entry Fact Action)} {r : Rule Fact Action} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {f : Fact} {rest : List (Prem Fact)}
    (hps : r.prems σ (freshVec pre.length r.nFresh) = Prem.linear (LFact.user f) :: rest) :
    ∃ t, es[t]? = some (.st (.user f)) ∧ (r.instAt σ hs pre.length).linear[0]? = some t ∧ t < pre.length := by
  have hl : 0 < hs.length := by have := hstep.checks.1; rw [hps] at this; simp at this; omega
  match hs, hl with
  | h₀ :: hs', _ =>
    have hp := hstep.prem (Prem.linear (LFact.user f), h₀) (by rw [hps]; simp)
    exact ⟨h₀, hp.2, by simp [Rule.instAt, mkInstance, hps, Prem.isLinear], hp.1⟩

/-- A stored initiator state: from `BindState_Init`, or from a step that consumed an earlier one. -/
theorem stI_prod (hes : ReachableE rules es) {t : Nat} {id a b ph ic : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_I id a b ph ic)))) :
    (∃ (p : List (Entry Fact Action)) (σ : BindState_Init.Vars) (hs : List Nat), StepAt rules es p BindState_Init σ hs ∧
      id = freshValue (p.length + 0) 32 ∧ ph = pub "m0" ∧ ic = pub "0" ∧ t = p.length + 2) ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (a0 b0 ph0 ic0 : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_I id a0 b0 ph0 ic0))) ∧ u < e ∧ t = e + 1 ∧
      ((ph0 = pub "m0" ∧ (∃ n, ph = ⟪pub "m2", n⟫) ∧ ic = ic0) ∨
        ((∃ n, ph0 = ⟪pub "m2", n⟫) ∧ ph = pub "m0" ∧ ic = S(ic0)))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf.1]; try dsimp only [BindState_Init.id]; rw [freshVec_get _ _ 0 (by decide)]), hf.2.2.2.1.symm,
        hf.2.2.2.2.symm, by simp [BindState_Init]⟩
  · simp only [I_m0, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + I_m0.nFresh, _, u, σ.ltkI, σ.pkR, pub "m0", σ.ic, hstep.event, hlu, ?_, by omega,
        by simp [I_m0],
        .inl ⟨rfl, ⟨_, hf.2.2.2.1.symm⟩, hf.2.2.2.2.symm⟩⟩
      rw [← hf.1]; exact hu
  · simp only [I_m2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + I_m2.nFresh, _, u, σ.ltkI, σ.pkR, ⟪pub "m2", σ.ni⟫, σ.ic, hstep.event, hlu, ?_,
        by simp [I_m2]; omega,
        by simp [I_m2], .inr ⟨⟨_, rfl⟩, hf.2.2.2.1.symm, hf.2.2.2.2.symm⟩⟩
      rw [← hf.1]; exact hu

/-- A stored responder state: from `BindState_Resp`, or from a step that consumed an earlier one. -/
theorem stR_prod (hes : ReachableE rules es) {t : Nat} {id a b ph rc : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_R id a b ph rc)))) :
    (∃ (p : List (Entry Fact Action)) (σ : BindState_Resp.Vars) (hs : List Nat), StepAt rules es p BindState_Resp σ hs ∧
      id = freshValue (p.length + 0) 32 ∧ ph = pub "m1" ∧ rc = pub "0" ∧ t = p.length + 2) ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (a0 b0 ph0 rc0 : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_R id a0 b0 ph0 rc0))) ∧ u < e ∧ t = e + 1 ∧
      ((ph0 = pub "m1" ∧ (∃ n m, ph = ⟪pub "m2", n, m⟫) ∧ rc = S(rc0)) ∨
        ((∃ n m, ph0 = ⟪pub "m2", n, m⟫) ∧ ph = pub "m1" ∧ rc = rc0))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Resp, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf.1]; try dsimp only [BindState_Resp.id]; rw [freshVec_get _ _ 0 (by decide)]), hf.2.2.2.1.symm,
        hf.2.2.2.2.symm, by simp [BindState_Resp]⟩
  · simp only [R_m1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + R_m1.nFresh, _, u, σ.ltkR, σ.pkI, pub "m1", σ.rc, hstep.event, hlu, ?_, by omega,
        by simp [R_m1],
        .inl ⟨rfl, ⟨_, _, hf.2.2.2.1.symm⟩, hf.2.2.2.2.symm⟩⟩
      rw [← hf.1]; exact hu
  · simp only [R_m2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
      refine .inr ⟨pre.length + R_m2.nFresh, _, u, σ.ltkR, σ.pkI, ⟪pub "m2", σ.ni, σ.nr⟫, σ.src, hstep.event,
        hlu, ?_, by omega, by simp [R_m2],
        .inr ⟨⟨_, _, rfl⟩, hf.2.2.2.1.symm, hf.2.2.2.2.symm⟩⟩
      rw [← hf.1]; exact hu

/-- **Initiator states of one `id` with the same kind of phase and the same counter are one fact.** -/
theorem stI_unique (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {t' : Nat} {id a b ph ic a' b' ph' : Bytes},
    es[t]? = some (.st (.user (Fact.St_I id a b ph ic))) → es[t']? = some (.st (.user (Fact.St_I id a' b' ph' ic))) →
    SameI ph ph' → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro t' id a b ph ic a' b' ph' ht ht' hph
  rcases stI_prod hes ht with ⟨p, σ, hs, hst, hid, hph0, hic, rfl⟩ |
      ⟨e, ri, u, a0, b0, ph0, ic0, he, hlu, hu, hue, rfl, hk⟩ <;>
    rcases stI_prod hes ht' with ⟨p', σ', hs', hst', hid', hph0', hic', rfl⟩ |
      ⟨e', ri', u', a0', b0', ph0', ic0', he', hlu', hu', hue', rfl, hk'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · exfalso
    rcases hph with ⟨-, rfl⟩ | ⟨n, n', rfl, -⟩
    · rcases hk' with ⟨-, ⟨n, hn⟩, -⟩ | ⟨-, -, hc⟩
      · exact pub_ne_pair hn
      · exact pub_ne_S (hic.symm.trans hc)
    · exact pub_ne_pair hph0.symm
  · exfalso
    rcases hph with ⟨rfl, -⟩ | ⟨n, n', -, rfl⟩
    · rcases hk with ⟨-, ⟨n, hn⟩, -⟩ | ⟨-, -, hc⟩
      · exact pub_ne_pair hn
      · exact pub_ne_S (hic'.symm.trans hc)
    · exact pub_ne_pair hph0'.symm
  · have huu : u = u' := by
      rcases hk with ⟨rfl, ⟨n, hn⟩, rfl⟩ | ⟨⟨n, rfl⟩, hm0, hc⟩ <;>
        rcases hk' with ⟨rfl, ⟨n', hn'⟩, hc'⟩ | ⟨⟨n', rfl⟩, hm0', hc'⟩
      · exact ih u (by omega) hu (by rw [hc']; exact hu') (.inl ⟨rfl, rfl⟩)
      · exfalso; rcases hph with ⟨h1, _⟩ | ⟨_, _, _, h2⟩
        · exact pub_ne_pair (h1.symm.trans hn)
        · exact pub_ne_pair (hm0'.symm.trans h2)
      · exfalso; rcases hph with ⟨_, h1⟩ | ⟨_, _, h2, _⟩
        · exact pub_ne_pair (h1.symm.trans hn')
        · exact pub_ne_pair (hm0.symm.trans h2)
      · have := S_inj (hc.symm.trans hc')
        subst this
        exact ih u (by omega) hu hu' (.inr ⟨n, n', rfl, rfl⟩)
    subst huu
    have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
    omega

theorem pub_ne_tuple3 {s : String} {a b c : Bytes} (h : pub s = ⟪a, b, c⟫) : False :=
  pub_ne_pair (a := a) (b := ⟪b, c⟫) (by simpa only [tuple] using h)

/-- A responder state in phase `<'m2', …>` holds a counter `S(…)`. -/
theorem stR_m2_S (hes : ReachableE rules es) {t : Nat} {id a b n m rc : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_R id a b ⟪pub "m2", n, m⟫ rc)))) :
    ∃ k, rc = S(k) := by
  rcases stR_prod hes ht with ⟨_, _, _, _, _, hph, _, _⟩ | ⟨_, _, _, _, _, _, rc0, _, _, _, _, _, hk⟩
  · exact (pub_ne_tuple3 hph.symm).elim
  · rcases hk with ⟨-, -, hc⟩ | ⟨-, hph, -⟩
    · exact ⟨rc0, hc⟩
    · exact (pub_ne_tuple3 hph.symm).elim

/-- **Responder states of one `id` with the same kind of phase and the same counter are one fact.** -/
theorem stR_unique (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {t' : Nat} {id a b ph rc a' b' ph' : Bytes},
    es[t]? = some (.st (.user (Fact.St_R id a b ph rc))) → es[t']? = some (.st (.user (Fact.St_R id a' b' ph' rc))) →
    SameR ph ph' → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro t' id a b ph rc a' b' ph' ht ht' hph
  rcases stR_prod hes ht with ⟨p, σ, hs, hst, hid, hph0, hrc, rfl⟩ |
      ⟨e, ri, u, a0, b0, ph0, rc0, he, hlu, hu, hue, rfl, hk⟩ <;>
    rcases stR_prod hes ht' with ⟨p', σ', hs', hst', hid', hph0', hrc', rfl⟩ |
      ⟨e', ri', u', a0', b0', ph0', rc0', he', hlu', hu', hue', rfl, hk'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · exfalso
    rcases hph with ⟨-, rfl⟩ | ⟨n, m, n', m', rfl, -⟩
    · rcases hk' with ⟨-, ⟨n, m, hn⟩, -⟩ | ⟨⟨n, m, rfl⟩, -, hc⟩
      · exact pub_ne_tuple3 hn
      · obtain ⟨k, hk⟩ := stR_m2_S hes hu'
        exact pub_ne_S (hrc.symm.trans (hc.trans hk))
    · exact pub_ne_tuple3 hph0.symm
  · exfalso
    rcases hph with ⟨rfl, -⟩ | ⟨n, m, n', m', -, rfl⟩
    · rcases hk with ⟨-, ⟨n, m, hn⟩, -⟩ | ⟨⟨n, m, rfl⟩, -, hc⟩
      · exact pub_ne_tuple3 hn
      · obtain ⟨k, hk⟩ := stR_m2_S hes hu
        exact pub_ne_S (hrc'.symm.trans (hc.trans hk))
    · exact pub_ne_tuple3 hph0'.symm
  · have huu : u = u' := by
      rcases hk with ⟨rfl, ⟨n, m, hn⟩, hc⟩ | ⟨⟨n, m, rfl⟩, hm1, hc⟩ <;>
        rcases hk' with ⟨rfl, ⟨n', m', hn'⟩, hc'⟩ | ⟨⟨n', m', rfl⟩, hm1', hc'⟩
      · have := S_inj (hc.symm.trans hc')
        subst this
        exact ih u (by omega) hu hu' (.inl ⟨rfl, rfl⟩)
      · exfalso; rcases hph with ⟨h1, _⟩ | ⟨_, _, _, _, _, h2⟩
        · exact pub_ne_tuple3 (h1.symm.trans hn)
        · exact pub_ne_tuple3 (hm1'.symm.trans h2)
      · exfalso; rcases hph with ⟨_, h1⟩ | ⟨_, _, _, _, h2, _⟩
        · exact pub_ne_tuple3 (h1.symm.trans hn')
        · exact pub_ne_tuple3 (hm1.symm.trans h2)
      · have : rc0 = rc0' := hc.symm.trans hc'
        subst this
        exact ih u (by omega) hu hu' (.inr ⟨n, m, n', m', rfl, rfl⟩)
    subst huu
    have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
    omega

/-- The kinds of steps that log `Counter(id, c)`. -/
def Kind (es : List (Entry Fact Action)) (t : Nat) (id c : Bytes) : Prop :=
  (∃ (q : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat), StepAt rules es q r σ hs ∧
    0 < r.nFresh ∧ id = freshValue (q.length + 0) 32 ∧ c = pub "0" ∧ t = q.length + r.nFresh) ∨
  (∃ (id0 : Bytes) (u : Nat) (ri : RuleInstance Action) (a b : Bytes), id = ⟪id0, pub "m0"⟫ ∧
    es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_I id0 a b (pub "m0") c)))) ∨
  (∃ (id0 : Bytes) (u : Nat) (ri : RuleInstance Action) (a b : Bytes), id = ⟪id0, pub "m1"⟫ ∧
    es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.St_R id0 a b (pub "m1") c)))) ∨
  (∃ (ic : Bytes) (u : Nat) (ri : RuleInstance Action) (a b n : Bytes), c = S(ic) ∧
    es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
    es[u]? = some (.st (.user (Fact.St_I id a b ⟪pub "m2", n⟫ ic)))) ∨
  (∃ (u : Nat) (ri : RuleInstance Action) (a b n m : Bytes), es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
    es[u]? = some (.st (.user (Fact.St_R id a b ⟪pub "m2", n, m⟫ c))))

theorem counter_kind (hes : ReachableE rules es) {t : Nat} {id c : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Counter id c))) : Kind es t id c := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es t _).1 h
  obtain ⟨pre, r, σ, hs, hst, rfl, rfl, hm⟩ := user_action_origin hes hri hmem
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Init, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq,
      false_or] at hm
    exact .inl ⟨pre, _, σ, hs, hst, by decide, by (rw [hm.1]; try dsimp only [BindState_Init.id]; rw [freshVec_get _ _ 0 (by decide)]), hm.2, rfl⟩
  · simp only [BindState_Resp, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq,
      false_or] at hm
    exact .inl ⟨pre, _, σ, hs, hst, by decide, by (rw [hm.1]; try dsimp only [BindState_Resp.id]; rw [freshVec_get _ _ 0 (by decide)]), hm.2, rfl⟩
  · simp only [I_m0, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inl ⟨σ.id, u, _, σ.ltkI, σ.pkR, hm.1, hst.event, hlu, by rw [hm.2]; exact hu⟩)
  · simp only [R_m1, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inl ⟨σ.id, u, _, σ.ltkR, σ.pkI, hm.1, hst.event, hlu, by rw [hm.2]; exact hu⟩))
  · simp only [I_m2, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inr (.inl ⟨σ.ic, u, _, σ.ltkI, σ.pkR, σ.ni, hm.2, hst.event, hlu,
      by rw [hm.1]; exact hu⟩)))
  · simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inr (.inl ⟨σ.ic, u, _, σ.ltkI, σ.pkR, σ.ni, hm.2, hst.event, hlu,
      by rw [hm.1]; exact hu⟩)))
  · simp only [R_m2, List.mem_cons, List.not_mem_nil, or_false, Action.Counter.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, -⟩ := first_lt hst rfl
    exact .inr (.inr (.inr (.inr ⟨u, _, σ.ltkR, σ.pkI, σ.ni, σ.nr, hst.event, hlu, by rw [hm.1, hm.2]; exact hu⟩)))

theorem tag_ne {id0 id1 : Bytes} {s s' : String} (hs : s ≠ s') (h : ⟪id0, pub s⟫ = ⟪id1, pub s'⟫) :
    False := hs (pub_eq_pub.1 (pair2_inj h).2)

/-- **Two steps that log the same `Counter(id, c)` are one step.** -/
theorem kind_unique (hes : ReachableE rules es) (hl : LinearE es) {t1 t2 : Nat} {id c : Bytes}
    (h1 : Kind es t1 id c) (h2 : Kind es t2 id c) : t1 = t2 := by
  rcases h1 with ⟨q, r, σ, hs, hst, hr, hid, hc, rfl⟩ | ⟨id0, u, ri, a, b, hid, he, hlu, hu⟩ |
      ⟨id0, u, ri, a, b, hid, he, hlu, hu⟩ | ⟨ic, u, ri, a, b, n, hc, he, hlu, hu⟩ |
      ⟨u, ri, a, b, n, m, he, hlu, hu⟩ <;>
    rcases h2 with ⟨q', r', σ', hs', hst', hr', hid', hc', rfl⟩ | ⟨id0', u', ri', a', b', hid', he', hlu', hu'⟩ |
      ⟨id0', u', ri', a', b', hid', he', hlu', hu'⟩ | ⟨ic', u', ri', a', b', n', hc', he', hlu', hu'⟩ |
      ⟨u', ri', a', b', n', m', he', hlu', hu'⟩
  -- fresh `id` and `'0'`
  · obtain ⟨hp, rfl, -⟩ := hst.fresh_unique rule_names_nodup hst' hr hr' (hid.symm.trans hid')
    omega
  · exact (fresh_ne_pair (hid.symm.trans hid')).elim
  · exact (fresh_ne_pair (hid.symm.trans hid')).elim
  · exact (pub_ne_S (hc.symm.trans hc')).elim
  · obtain ⟨k, hk⟩ := stR_m2_S hes hu'
    exact (pub_ne_S (hc.symm.trans hk)).elim
  -- `<id0, 'm0'>`
  · exact (fresh_ne_pair (hid'.symm.trans hid)).elim
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    have := stI_unique hes hl u hu hu' (.inl ⟨rfl, rfl⟩)
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  · exact (tag_ne (by decide) (hid.symm.trans hid')).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stI_id hes hu'
    exact (fresh_ne_pair (hpid.symm.trans hid)).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stR_id hes hu'
    exact (fresh_ne_pair (hpid.symm.trans hid)).elim
  -- `<id0, 'm1'>`
  · exact (fresh_ne_pair (hid'.symm.trans hid)).elim
  · exact (tag_ne (by decide) (hid.symm.trans hid')).elim
  · obtain ⟨rfl, -⟩ := pair2_inj (hid.symm.trans hid')
    have := stR_unique hes hl u hu hu' (.inl ⟨rfl, rfl⟩)
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stI_id hes hu'
    exact (fresh_ne_pair (hpid.symm.trans hid)).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stR_id hes hu'
    exact (fresh_ne_pair (hpid.symm.trans hid)).elim
  -- `S(ic)`, initiator
  · exact (pub_ne_S (hc'.symm.trans hc)).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stI_id hes hu
    exact (fresh_ne_pair (hpid.symm.trans hid')).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stI_id hes hu
    exact (fresh_ne_pair (hpid.symm.trans hid')).elim
  · have := S_inj (hc.symm.trans hc')
    subst this
    have := stI_unique hes hl u hu hu' (.inr ⟨n, n', rfl, rfl⟩)
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  · exact (r_ne_i hes hu' hu).elim
  -- counter of a responder state `<'m2', …>`
  · obtain ⟨k, hk⟩ := stR_m2_S hes hu
    exact (pub_ne_S (hc'.symm.trans hk)).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stR_id hes hu
    exact (fresh_ne_pair (hpid.symm.trans hid')).elim
  · obtain ⟨p, σp, hsp, -, hpid⟩ := stR_id hes hu
    exact (fresh_ne_pair (hpid.symm.trans hid')).elim
  · exact (r_ne_i hes hu hu').elim
  · have := stR_unique hes hl u hu hu' (.inr ⟨n, m, n', m', rfl, rfl⟩)
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1

end

theorem count_unique_proof : count_unique := by
  rintro tr h hlin - id c i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  exact kind_unique hes hl (counter_kind hes hi) (counter_kind hes hj)

end counter_example.Proofs
