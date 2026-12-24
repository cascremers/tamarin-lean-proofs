/-
  Design document §16 (D70): `injectivity` of `examples/csf17/counter-protocol.spthy`, from the
  origin lemmas and `Linear`, without hypotheses.

  Every `Injectivity(id, a, b)` is logged by a step of a session's state chain, which consumes a
  state of `id` and (except `I_detect`) stores the next one. The output `b` of a step is the input
  `a` of the step that consumes the state it stores: a fresh nonce (`I_m0`, `R_m1`), which the
  pending state carries, or a counter (`I_m2`, `R_m2`), which the next state carries; counters are
  never fresh values, and states of one `id` with the same kind of phase and counter are one fact
  (`stI_unique`, `stR_unique`). So `Injectivity(id, n1, n2) @ i` and `Injectivity(id, n2, n3) @ j`
  with `i < j` are consecutive steps: `j` consumes the state stored by `i`. A third step of `id`
  strictly between them would consume a state that overlaps it, which `no_overlap` excludes.
-/
import Distribution.examples.csf17.counter_protocol.Theory
import Distribution.examples.csf17.counter_protocol.CounterProtocolProofs
import Distribution.examples.csf17.counter_protocol.CounterProtocolCountProofs

open DY Tamarin
open Tamarin.Notation

namespace counter_example.Proofs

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

/-- The counter of an initiator state is `'0'` or `S(…)`. -/
theorem stI_ctr (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b ph ic : Bytes},
    es[t]? = some (.st (.user (Fact.St_I id a b ph ic))) → ic = pub "0" ∨ ∃ k, ic = S(k) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph ic ht
  rcases stI_prod hes ht with ⟨-, -, -, -, -, -, hic, -⟩ | ⟨e, ri, u, a0, b0, ph0, ic0, -, -, hu, hue, rfl, hk⟩
  · exact .inl hic
  · rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, hic⟩
    · exact ih u (by omega) hu
    · exact .inr ⟨_, hic⟩

theorem stR_ctr (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b ph rc : Bytes},
    es[t]? = some (.st (.user (Fact.St_R id a b ph rc))) → rc = pub "0" ∨ ∃ k, rc = S(k) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph rc ht
  rcases stR_prod hes ht with ⟨-, -, -, -, -, -, hrc, -⟩ | ⟨e, ri, u, a0, b0, ph0, rc0, -, -, hu, hue, rfl, hk⟩
  · exact .inl hrc
  · rcases hk with ⟨-, -, hrc⟩ | ⟨-, -, rfl⟩
    · exact .inr ⟨_, hrc⟩
    · exact ih u (by omega) hu

theorem ctr_ne_fresh {c : Bytes} {n : Nat} (hc : c = pub "0" ∨ ∃ k, c = S(k)) (h : c = freshValue n 32) :
    False := by
  rcases hc with rfl | ⟨k, rfl⟩
  · exact fresh_ne_pub h.symm
  · exact fresh_ne_S h.symm

/-- A stored `St_R(…, <'m2', ni, nr>, …)`: from the `R_m1` step with the fresh value `nr`. -/
theorem stR_m2 (hes : ReachableE rules es) {t : Nat} {id ka kb ni nr rc : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_R id ka kb ⟪pub "m2", ni, nr⟫ rc)))) :
    ∃ p σ hs, StepAt rules es p R_m1 σ hs ∧ nr = freshValue (p.length + 0) 32 ∧ t = p.length + R_m1.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Resp, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      exact (pub_ne_tuple3 hf.2.2.2.1).elim
  · simp only [R_m1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      have := tuple_inj sig_known rfl (by simp) hf.2.2.2.1
      simp only [List.cons.injEq, and_true, true_and] at this
      exact ⟨pre, σ, hs, hstep, by (rw [← this.2]; try dsimp only [R_m1.m1, R_m1.nr]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp only [R_m2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      exact (pub_ne_tuple3 hf.2.2.2.1).elim

theorem rootI (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b ph ic : Bytes},
    es[t]? = some (.st (.user (Fact.St_I id a b ph ic))) →
    ∃ p σ hs, StepAt rules es p BindState_Init σ hs ∧ id = freshValue (p.length + 0) 32 ∧ p.length + 2 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph ic ht
  rcases stI_prod hes ht with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, ic0, -, -, hu, hue, rfl, -⟩
  · exact ⟨p, σ, hs, hst, hid, Nat.le_refl _⟩
  · obtain ⟨p, σ, hs, hst, hid, hle⟩ := ih u (by omega) hu
    exact ⟨p, σ, hs, hst, hid, by omega⟩

theorem rootR (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b ph rc : Bytes},
    es[t]? = some (.st (.user (Fact.St_R id a b ph rc))) →
    ∃ p σ hs, StepAt rules es p BindState_Resp σ hs ∧ id = freshValue (p.length + 0) 32 ∧ p.length + 2 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b ph rc ht
  rcases stR_prod hes ht with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, rc0, -, -, hu, hue, rfl, -⟩
  · exact ⟨p, σ, hs, hst, hid, Nat.le_refl _⟩
  · obtain ⟨p, σ, hs, hst, hid, hle⟩ := ih u (by omega) hu
    exact ⟨p, σ, hs, hst, hid, by omega⟩

/-- Of two stored initiator states of one session, the earlier is consumed before the later is stored. -/
theorem no_overlapI (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_I id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_I id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ ri.linear[0]? = some t1 ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stI_prod hes ht2 with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, ic0, he, hlu, hu, hue, rfl, -⟩
  · obtain ⟨p', σ', hs', hst', hid', hle⟩ := rootI hes t1 ht1
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hlu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hu ht1
      have := (hl _ _ 0 0 _ _ _ hc he huc hlu).1
      omega

theorem no_overlapR (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_R id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_R id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ ri.linear[0]? = some t1 ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stR_prod hes ht2 with ⟨p, σ, hs, hst, hid, -, -, rfl⟩ | ⟨e, ri, u, a0, b0, ph0, rc0, he, hlu, hu, hue, rfl, -⟩
  · obtain ⟨p', σ', hs', hst', hid', hle⟩ := rootR hes t1 ht1
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hlu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hu ht1
      have := (hl _ _ 0 0 _ _ _ hc he huc hlu).1
      omega

/-- The shapes of the steps that log `Injectivity(id, a, b)`: the state each consumes, and what it
    stores at the next index. -/
def InjShape (es : List (Entry Fact Action)) (e u : Nat) (id a b : Bytes) : Prop :=
  (∃ x y ic pre σ hs, StepAt rules es pre I_m0 σ hs ∧ e = pre.length + 1 ∧
      es[u]? = some (.st (.user (Fact.St_I id x y (pub "m0") ic))) ∧ a = ic ∧ b = freshValue (pre.length + 0) 32 ∧
      es[e + 1]? = some (.st (.user (Fact.St_I id x y ⟪pub "m2", b⟫ ic)))) ∨
  (∃ x y ni ic, es[u]? = some (.st (.user (Fact.St_I id x y ⟪pub "m2", ni⟫ ic))) ∧ a = ni ∧
      b = S(ic) ∧ es[e + 1]? = some (.st (.user (Fact.St_I id x y (pub "m0") S(ic))))) ∨
  (∃ x y ni ic, es[u]? = some (.st (.user (Fact.St_I id x y ⟪pub "m2", ni⟫ ic))) ∧ a = ni ∧
      b = S(ic) ∧
      es[e + 1]? = some (.st (.user (Fact.Remediate_Compromise id x y (pub "m0") S(ic))))) ∨
  (∃ x y rc pre σ hs, StepAt rules es pre R_m1 σ hs ∧ e = pre.length + 1 ∧
      es[u]? = some (.st (.user (Fact.St_R id x y (pub "m1") rc))) ∧ a = rc ∧ b = freshValue (pre.length + 0) 32 ∧
      ∃ ni, es[e + 1]? = some (.st (.user (Fact.St_R id x y ⟪pub "m2", ni, b⟫ S(rc))))) ∨
  (∃ x y ni nr src, es[u]? = some (.st (.user (Fact.St_R id x y ⟪pub "m2", ni, nr⟫ src))) ∧ a = nr ∧
      b = src ∧ es[e + 1]? = some (.st (.user (Fact.St_R id x y (pub "m1") src))))

theorem inj_step (hes : ReachableE rules es) {e : Nat} {id a b : Bytes}
    (h : ActionAt (build es) e (LAction.user (Action.Injectivity id a b))) :
    ∃ ri u, es[e]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ u < e ∧ InjShape es e u id a b := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es e _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, -, hm⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [I_m0, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    refine ⟨_, u, hstep.event, hlu, by simp only [I_m0]; omega, .inl ⟨_, _, _, pre, σ, hs, hstep, rfl, hu, rfl,
      by (try dsimp only [I_m0.ni]; rw [freshVec_get _ _ 0 (by decide)]), hstep.conc 0 (by simp [I_m0])⟩⟩
  · simp only [R_m1, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    refine ⟨_, u, hstep.event, hlu, by simp only [R_m1]; omega, .inr (.inr (.inr (.inl ⟨_, _, _, pre, σ, hs, hstep, rfl,
      hu, rfl, by (try dsimp only [R_m1.m1, R_m1.nr]; rw [freshVec_get _ _ 0 (by decide)]), _, hstep.conc 0 (by simp [R_m1])⟩)))⟩
  · simp only [I_m2, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact ⟨_, u, hstep.event, hlu, by simp only [I_m2]; omega, .inr (.inl ⟨_, _, _, _, hu, rfl, rfl,
      hstep.conc 0 (by simp [I_m2])⟩)⟩
  · simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact ⟨_, u, hstep.event, hlu, by simp only [I_detect]; omega, .inr (.inr (.inl ⟨_, _, _, _, hu, rfl, rfl,
      hstep.conc 0 (by simp [I_detect])⟩))⟩
  · simp only [R_m2, List.mem_cons, List.not_mem_nil, or_false, Action.Injectivity.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlu, hult⟩ := first_lt hstep rfl
    exact ⟨_, u, hstep.event, hlu, by simp only [R_m2]; omega, .inr (.inr (.inr (.inr ⟨_, _, _, _, _, hu, rfl, rfl,
      hstep.conc 0 (by simp [R_m2])⟩)))⟩

theorem inj_consumed {e u : Nat} {id a b : Bytes} (h : InjShape es e u id a b) :
    (∃ x y p c, es[u]? = some (.st (.user (Fact.St_I id x y p c)))) ∨
      (∃ x y p c, es[u]? = some (.st (.user (Fact.St_R id x y p c)))) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hu, -⟩ | ⟨_, _, _, _, hu, -⟩ | ⟨_, _, _, _, hu, -⟩ |
    ⟨_, _, _, _, _, _, _, _, hu, -⟩ | ⟨_, _, _, _, _, hu, -⟩
  · exact .inl ⟨_, _, _, _, hu⟩
  · exact .inl ⟨_, _, _, _, hu⟩
  · exact .inl ⟨_, _, _, _, hu⟩
  · exact .inr ⟨_, _, _, _, hu⟩
  · exact .inr ⟨_, _, _, _, hu⟩

/-- **The step linked to `i` by its output consumes the state that `i` stores.** -/
theorem succ_state (hes : ReachableE rules es) (hl : LinearE es) {i j ui uj : Nat} {ri : RuleInstance Action}
    {id n1 n2 n3 : Bytes} (hei : es[i]? = some (.ev ri)) (hli : ri.linear[0]? = some ui)
    (hsi : InjShape es i ui id n1 n2) (hsj : InjShape es j uj id n2 n3) :
    uj = i + 1 ∧ ((∃ x y p c, es[i + 1]? = some (.st (.user (Fact.St_I id x y p c)))) ∨
      (∃ x y p c, es[i + 1]? = some (.st (.user (Fact.St_R id x y p c))))) := by
  have hnf0 : I_m0.nFresh = 1 := rfl
  have hnf1 : R_m1.nFresh = 1 := rfl
  rcases hsi with ⟨xi, yi, ici, prei, σi, hsi', hsti, rfl, hui, -, hb, hc⟩ | ⟨xi, yi, nii, ici, hui, -, hb, hc⟩ |
      ⟨xi, yi, nii, ici, hui, -, hb, hc⟩ | ⟨xi, yi, rci, prei, σi, hsi', hsti, rfl, hui, -, hb, nii, hc⟩ |
      ⟨xi, yi, nii, nri, srci, hui, -, hb, hc⟩ <;>
    rcases hsj with ⟨xj, yj, icj, prej, σj, hsj', hstj, -, huj, haj, -, -⟩ | ⟨xj, yj, nij, icj, huj, haj, -, -⟩ |
      ⟨xj, yj, nij, icj, huj, haj, -, -⟩ | ⟨xj, yj, rcj, prej, σj, hsj', hstj, -, huj, haj, -, -⟩ |
      ⟨xj, yj, nij, nrj, srcj, huj, haj, -, -⟩
  -- `i` is `I_m0`: its output is its fresh nonce
  · exact (ctr_ne_fresh (stI_ctr hes uj huj) (haj.symm.trans hb)).elim
  · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := stI_m2 hes huj
    obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
    exact ⟨by omega, .inl ⟨_, _, _, _, hc⟩⟩
  · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := stI_m2 hes huj
    obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
    exact ⟨by omega, .inl ⟨_, _, _, _, hc⟩⟩
  · exact (r_ne_i hes huj hui).elim
  · exact (r_ne_i hes huj hui).elim
  -- `i` is `I_m2`: its output is the next counter
  · rw [show icj = S(ici) from haj.symm.trans hb] at huj
    exact ⟨stI_unique hes hl uj huj hc (.inl ⟨rfl, rfl⟩), .inl ⟨_, _, _, _, hc⟩⟩
  · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := stI_m2 hes huj
    exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
  · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := stI_m2 hes huj
    exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
  · exact (r_ne_i hes huj hui).elim
  · exact (r_ne_i hes huj hui).elim
  -- `i` is `I_detect`: no step consumes a state after it
  · rw [show icj = S(ici) from haj.symm.trans hb] at huj
    rcases stI_prod hes huj with ⟨-, -, -, -, -, -, hic, -⟩ | ⟨e', ri', u', a0, b0, ph0, ic0, he', hlu', hu', -, hje, hk⟩
    · exact (pub_ne_S hic.symm).elim
    · rcases hk with ⟨-, ⟨n, hn⟩, -⟩ | ⟨⟨n, rfl⟩, -, hic⟩
      · exact (pub_ne_pair hn).elim
      · obtain rfl := S_inj hic
        have := stI_unique hes hl u' hu' hui (.inr ⟨n, nii, rfl, rfl⟩)
        subst this
        have := (hl _ _ 0 0 _ _ _ he' hei hlu' hli).1
        subst this
        rw [← hje, huj] at hc
        simp at hc
  · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := stI_m2 hes huj
    exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
  · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := stI_m2 hes huj
    exact (fresh_ne_S (hn.symm.trans (haj.symm.trans hb))).elim
  · exact (r_ne_i hes huj hui).elim
  · exact (r_ne_i hes huj hui).elim
  -- `i` is `R_m1`: its output is its fresh nonce
  · exact (r_ne_i hes hui huj).elim
  · exact (r_ne_i hes hui huj).elim
  · exact (r_ne_i hes hui huj).elim
  · exact (ctr_ne_fresh (stR_ctr hes uj huj) (haj.symm.trans hb)).elim
  · obtain ⟨p, σp, hsp, hstp, hn, rfl⟩ := stR_m2 hes huj
    obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hstp (by decide) (by decide) (hb.symm.trans (haj.trans hn))
    exact ⟨by omega, .inr ⟨_, _, _, _, hc⟩⟩
  -- `i` is `R_m2`: its output is its counter
  · exact (r_ne_i hes hui huj).elim
  · exact (r_ne_i hes hui huj).elim
  · exact (r_ne_i hes hui huj).elim
  · rw [show rcj = srci from haj.symm.trans hb] at huj
    exact ⟨stR_unique hes hl uj huj hc (.inl ⟨rfl, rfl⟩), .inr ⟨_, _, _, _, hc⟩⟩
  · obtain ⟨p, σp, hsp, hstp, hn, -⟩ := stR_m2 hes huj
    exact (ctr_ne_fresh (stR_ctr hes ui hui) (hb.symm.trans (haj.trans hn))).elim

end

theorem injectivity_proof : injectivity := by
  intro tr h hlin _ id n1 n2 n3 i j on1 on2 k ⟨hi, hj, hk, hkj⟩ hik
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, ui, hei, hli, -, hsi⟩ := inj_step hes hi
  obtain ⟨rj, uj, hej, hlj, huje, hsj⟩ := inj_step hes hj
  obtain ⟨rk, uk, hek, hlk, huke, hsk⟩ := inj_step hes hk
  obtain ⟨rfl, hkind⟩ := succ_state hes hl hei hli hsi hsj
  rcases hkind with ⟨x, y, p, c, hI⟩ | ⟨x, y, p, c, hR⟩ <;>
    rcases inj_consumed hsk with ⟨x', y', p', c', hkI⟩ | ⟨x', y', p', c', hkR⟩
  · rcases Nat.lt_trichotomy uk (i + 1) with h1 | rfl | h1
    · obtain ⟨c0, r0, hc0, hl0, hc0i⟩ := no_overlapI hes hl (i + 1) h1 hkI hI
      have := (hl _ _ 0 0 _ _ _ hc0 hek hl0 hlk).1
      omega
    · have := (hl _ _ 0 0 _ _ _ hek hej hlk hlj).1
      omega
    · obtain ⟨c0, r0, hc0, hl0, hc0k⟩ := no_overlapI hes hl uk h1 hI hkI
      have := (hl _ _ 0 0 _ _ _ hc0 hej hl0 hlj).1
      omega
  · exact r_ne_i hes hkR hI
  · exact r_ne_i hes hR hkI
  · rcases Nat.lt_trichotomy uk (i + 1) with h1 | rfl | h1
    · obtain ⟨c0, r0, hc0, hl0, hc0i⟩ := no_overlapR hes hl (i + 1) h1 hkR hR
      have := (hl _ _ 0 0 _ _ _ hc0 hek hl0 hlk).1
      omega
    · have := (hl _ _ 0 0 _ _ _ hek hej hlk hlj).1
      omega
    · obtain ⟨c0, r0, hc0, hl0, hc0k⟩ := no_overlapR hes hl uk h1 hR hkR
      have := (hl _ _ 0 0 _ _ _ hc0 hej hl0 hlj).1
      omega

end counter_example.Proofs
