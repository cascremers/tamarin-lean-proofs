/-
  Design document §16 (D70): `sessions_injective` of `examples/csf17/iso-iec9798-modified.spthy`, from
  the origin lemmas, `Linear` and the restriction `pairings_unique`, without hypotheses.

  An initiator session's states `St_I(id, …)` form a chain: each is stored by `BindState_Init` (for a
  fresh `~id`) or by a step that consumes a state of the same `id`; so of two stored states of one
  `id`, the earlier is consumed before the later is stored (`no_overlap`). A `Begin('I', pks, n, c)`
  is the `I_1` step whose fresh `~ni` is `n`, storing the state `<'m2', n>`; a `Session('I', pks, …)`
  consumes a state `<'m2', ni>`, stored by the `I_1` step of `ni`. Sessions with the same `pks` have
  the same `id`: their roots `Paired(id, 'I', ka, kb)` coincide by `pairings_unique`. Both parts of
  the lemma then follow from `no_overlap` and the uniqueness of consumers.
-/
import Distribution.examples.csf17.iso_iec9798_modified.Theory
import Distribution.examples.csf17.iso_iec9798_modified.Csf17Iso9798Proofs

open DY Tamarin
open Tamarin.Notation

namespace ISO_IEC9798_3_3_Modified

section

variable {es : List (Entry Fact Action)}

theorem same_consumer (hl : LinearE es) {e1 e2 u : Nat} {r1 r2 : RuleInstance Action}
    (he1 : es[e1]? = some (.ev r1)) (he2 : es[e2]? = some (.ev r2)) (h1 : u ∈ r1.linear) (h2 : u ∈ r2.linear) :
    e1 = e2 := by
  obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 h2
  exact (hl _ _ _ _ _ _ _ he1 he2 hk1 hk2).1

theorem prem_first {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hst : StepAt rules es pre r σ hs) {p0 : Prem Fact} {rest : List (Prem Fact)}
    (hp : r.prems σ (freshVec pre.length r.nFresh) = p0 :: rest) (h0 : p0.isLinear = true) :
    ∃ u, u ∈ (r.instAt σ hs pre.length).linear ∧ u < pre.length ∧ es[u]? = some (.st p0.fact) := by
  have hln : hs.length = (r.prems σ (freshVec pre.length r.nFresh)).length := hst.checks.1
  rw [hp] at hln
  match hs, hln with
  | u0 :: hs', _ =>
    obtain ⟨hlt, hf⟩ := hst.prem (p0, u0) (by rw [hp]; simp)
    refine ⟨u0, ?_, hlt, hf⟩
    simp [Rule.instAt, mkInstance, hp, h0]

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem pair2 {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem pub_ne_pair' {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem tuple_hd {a a' b b' : Bytes} {r r' : List Bytes} (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) :
    a = a' := by
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h
  have := (node_inj h).2
  simp only [List.cons.injEq] at this
  exact this.1

theorem fv0 {n : Nat} (b : Nat) (h : 0 < n) : (freshVec b n)[0] = freshValue b 32 := by
  rw [freshVec_get _ _ 0 h]; rfl

theorem pk_inj' {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)] at h
  simpa using (node_inj h).2

/-- How a stored initiator state was made. -/
theorem sti_step (hes : ReachableE rules es) {t : Nat} {id a b x cm c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_I id a b x cm c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ t = pre.length + 2 ∧ id = freshValue pre.length 32 ∧
       a = σ.ltkA ∧ b = pk(σ.ltkB) ∧ x = pub "m1") ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (x' cm' c' : Bytes), es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧
       u < e ∧ es[u]? = some (.st (.user (Fact.St_I id a b x' cm' c'))) ∧ t = e + 1 ∧
       ∀ n, x = ⟪pub "m2", n⟫ → ∃ pre σ hs, StepAt rules es pre I_1 σ hs ∧ e = pre.length + 1 ∧
         n = freshValue pre.length 32) := by
  obtain ⟨pre, r, σ, hs, c0, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R,
    I_2_complete, I_2_detect] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hc hf
    match c0, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, -⟩ := hf
      exact .inl ⟨pre, σ, hs, hstep, rfl, h1.symm.trans (fv0 _ (by decide)), h2.symm, h3.symm, h4.symm⟩
  · simp only [I_1, List.length_cons, List.length_nil] at hc hf
    match c0, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, -⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr ⟨_, _, u, _, _, _, hstep.event, hu, by simp only [I_1]; omega, hfu, rfl, fun n hn => ⟨pre, σ, hs, hstep, rfl, ?_⟩⟩
      rw [← h4] at hn
      exact (pair2 hn).2.symm.trans (fv0 _ (by decide))
  · simp only [I_2_complete, List.length_cons, List.length_nil] at hc hf
    match c0, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, -⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr ⟨_, _, u, _, _, _, hstep.event, hu, by simp only [I_2_complete]; omega, hfu, rfl, fun n hn => ?_⟩
      rw [← h4] at hn; exact (pub_ne_pair' hn).elim

/-- Every stored initiator state goes back to its `BindState_Init`. -/
theorem sti_root (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b x cm c : Bytes},
    es[t]? = some (.st (.user (Fact.St_I id a b x cm c))) →
    ∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ pre.length + 2 ≤ t ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b x cm c ht
  rcases sti_step hes ht with ⟨pre, σ, hs, hst, rfl, h1, h2, h3, -⟩ | ⟨e, ri, u, x', cm', c', -, -, hue, hfu, rfl, -⟩
  · exact ⟨pre, σ, hs, hst, Nat.le_refl _, h1, h2, h3⟩
  · obtain ⟨pre, σ, hs, hst, hle, h1, h2, h3⟩ := ih u (by omega) hfu
    exact ⟨pre, σ, hs, hst, by omega, h1, h2, h3⟩

/-- **Of two stored states of one session, the earlier is consumed before the later is stored.** -/
theorem no_overlap (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 x1 m1 c1 a2 b2 x2 m2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_I id a1 b1 x1 m1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_I id a2 b2 x2 m2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ t1 ∈ ri.linear ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 x1 m1 c1 a2 b2 x2 m2 c2 h12 ht1 ht2
  rcases sti_step hes ht2 with ⟨pre, σ, hs, hst, rfl, hid, -, -, -⟩ | ⟨e, ri, u, x', cm', c', he, hu, hue, hfu, rfl, -⟩
  · obtain ⟨pre', σ', hs', hst', hle, hid', -, -⟩ := sti_root hes t1 ht1
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hfu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hfu ht1
      have := same_consumer hl hc he huc hu
      omega

/-- A `Begin` is an `I_1` step, whose fresh nonce it names, storing the state `<'m2', n>`. -/
theorem begin_src (hes : ReachableE rules es) {t : Nat} {role pks n c : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Begin role pks n c))) :
    role = pub "I" ∧ ∃ pre σ hs, StepAt rules es pre I_1 σ hs ∧ t = pre.length + 1 ∧ n = freshValue pre.length 32 ∧
      pks = ⟪pk(σ.ltkA), σ.pkB⟫ ∧
      es[t + 1]? = some (.st (.user (Fact.St_I σ.id σ.ltkA σ.pkB ⟪pub "m2", n⟫ σ.commitmsg σ.commit))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R,
    I_2_complete, I_2_detect] at hm; done)
  simp only [I_1, List.mem_cons, List.not_mem_nil, or_false, Action.Begin.injEq, reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine ⟨rfl, pre, σ, hs, hst, rfl, fv0 _ (by decide), rfl, ?_⟩
  exact hst.conc 0 (by simp [I_1])

/-- An initiator's `Session` consumes a state `<'m2', ni>` of its keys, with `ni` its nonce. -/
theorem sess_src (hes : ReachableE rules es) {t : Nat} {pks d : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Session (pub "I") pks d))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b ni cm c nr proof nc : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_I id a b ⟪pub "m2", ni⟫ cm c))) ∧
      pks = ⟪pk(a), b⟫ ∧ d = ⟪ni, c, nr, proof, nc⟫ := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R,
    I_2_complete, I_2_detect, pub_eq_pub] at hm; done)
  · simp only [I_2_complete, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq, true_and, false_or] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, _, _, _, hst.event, hu, by simp only [I_2_complete]; omega, hfu, rfl, rfl⟩
  · simp only [I_2_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq, true_and, false_or] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, _, _, _, hst.event, hu, by simp only [I_2_detect]; omega, hfu, rfl, rfl⟩

/-- Initiator states with the same keys belong to one session (`pairings_unique`). -/
theorem same_id (hes : ReachableE rules es)
    (hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j)
    {u0 u2 : Nat} {id0 id2 a b x0 m0 c0 x2 m2 c2 : Bytes}
    (h0 : es[u0]? = some (.st (.user (Fact.St_I id0 a b x0 m0 c0))))
    (h2 : es[u2]? = some (.st (.user (Fact.St_I id2 a b x2 m2 c2)))) : id0 = id2 := by
  obtain ⟨q0, σ0, hs0, hst0, -, hid0, ha0, hb0⟩ := sti_root hes u0 h0
  obtain ⟨q2, σ2, hs2, hst2, -, hid2, ha2, hb2⟩ := sti_root hes u2 h2
  have hk : σ0.ltkB = σ2.ltkB := pk_inj' (hb0.symm.trans hb2)
  have hP0 := act_of_step hst0 (a := Action.Paired (freshVec q0.length BindState_Init.nFresh)[0] (pub "I") σ0.ltkA σ0.ltkB)
    (by simp [BindState_Init])
  have hP2 := act_of_step hst2 (a := Action.Paired (freshVec q2.length BindState_Init.nFresh)[0] (pub "I") σ2.ltkA σ2.ltkB)
    (by simp [BindState_Init])
  rw [← ha2, ha0, ← hk] at hP2
  have := hpu _ _ _ _ _ _ _ ⟨hP0, hP2⟩
  have hq : q0.length = q2.length := by simp only [BindState_Init] at this; omega
  rw [hid0, hid2, hq]

theorem I_1_not_session {pre : List (Entry Fact Action)} {σ : I_1.Vars} {hs : List Nat}
    (hst : StepAt rules es pre I_1 σ hs) {pks d : Bytes}
    (h : ActionAt (build es) (pre.length + I_1.nFresh) (LAction.user (Action.Session (pub "I") pks d))) : False := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es _ _).1 h
  rw [hst.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simp [Rule.instAt, mkInstance, I_1] at hmem

end

theorem sessions_injective_proof : sessions_injective := by
  intro tr h hlin hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  have hnf : I_1.nFresh = 1 := rfl
  have hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j := hres.2.2.1
  refine ⟨?_, ?_⟩
  · intro role pks n2 c2 data data2 t0 t1 t2 ⟨h02, hs0, hs2, hb1⟩
    obtain ⟨rfl, pre1, σ1, hs1, hst1, rfl, hn, hpk, hf1⟩ := begin_src hes hb1
    obtain ⟨r0, u0, id0, a0, b0, n0, cm0, c0', q0', p0, nc0, he0, hu0, hu0t, hf0, hpk0, -⟩ := sess_src hes hs0
    obtain ⟨r2, u2, id2, a2, b2, m2, cm2, c2', q2', p2, nc2, he2, hu2, hu2t, hf2, hpk2, hd2⟩ := sess_src hes hs2
    have hm2 : n2 = m2 := tuple_hd hd2
    -- the state consumed at `t2` is the one stored by the `Begin` step
    have hu2e : u2 = pre1.length + I_1.nFresh + 1 := by
      rcases sti_step hes hf2 with ⟨-, -, -, -, -, -, -, -, hx⟩ | ⟨e, ri, u, x', cm', c', -, -, -, -, rfl, hI⟩
      · exact (pub_ne_pair' hx.symm).elim
      · obtain ⟨pre', σ', hs', hst', rfl, hn'⟩ := hI m2 rfl
        rw [← hm2, hn] at hn'
        have h0 : freshValue (pre1.length + 0) 32 = freshValue (pre'.length + 0) 32 := by simpa using hn'
        obtain ⟨hp, -, -⟩ := hst1.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
        simp only [I_1]; omega
    subst hu2e
    have hp := hpk0.symm.trans hpk2
    obtain ⟨ha, rfl⟩ := pair2 hp
    obtain rfl := pk_inj' ha
    obtain rfl := same_id hes hpu hf0 hf2
    rcases Nat.lt_or_ge t0 (pre1.length + I_1.nFresh) with hlt | hge
    · exact hlt
    exfalso
    rcases Nat.lt_trichotomy u0 (pre1.length + I_1.nFresh + 1) with h | h | h
    · obtain ⟨c, rc, hc, h0c, hcu⟩ := no_overlap hes hl _ h hf0 hf2
      have hct := same_consumer hl hc he0 h0c hu0
      have ht01 : t0 = pre1.length + I_1.nFresh := by omega
      subst ht01
      exact I_1_not_session hst1 hs0
    · subst h
      have := same_consumer hl he0 he2 hu0 hu2
      omega
    · obtain ⟨c, rc, hc, h2c, hcu⟩ := no_overlap hes hl _ h hf2 hf0
      have := same_consumer hl hc he2 h2c hu2
      omega
  · intro role pks n c data n2 data2 t0 t1 t2 ⟨h02, hb0, hs1, hs2, hne⟩
    obtain ⟨rfl, pre0, σ0, hs0, hst0, rfl, hn, hpk, hf0⟩ := begin_src hes hb0
    obtain ⟨r1, u1, id1, a1, b1, m1, cm1, c1', q1', p1, nc1, he1, hu1, hu1t, hf1, hpk1, hd1⟩ := sess_src hes hs1
    obtain ⟨r2, u2, id2, a2, b2, m2, cm2, c2', q2', p2, nc2, he2, hu2, hu2t, hf2, hpk2, hd2⟩ := sess_src hes hs2
    have hm1 : n = m1 := tuple_hd hd1
    have hm2 : n2 = m2 := (pair2 hd2).1
    have hu1e : u1 = pre0.length + I_1.nFresh + 1 := by
      rcases sti_step hes hf1 with ⟨-, -, -, -, -, -, -, -, hx⟩ | ⟨e, ri, u, x', cm', c', -, -, -, -, rfl, hI⟩
      · exact (pub_ne_pair' hx.symm).elim
      · obtain ⟨pre', σ', hs', hst', rfl, hn'⟩ := hI m1 rfl
        rw [← hm1, hn] at hn'
        have h0 : freshValue (pre0.length + 0) 32 = freshValue (pre'.length + 0) 32 := by simpa using hn'
        obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
        simp only [I_1]; omega
    subst hu1e
    have hp := hpk1.symm.trans hpk2
    obtain ⟨ha, rfl⟩ := pair2 hp
    obtain rfl := pk_inj' ha
    obtain rfl := same_id hes hpu hf1 hf2
    rcases Nat.lt_or_ge t1 t2 with hlt | hge
    · exact hlt
    exfalso
    rcases Nat.lt_trichotomy (pre0.length + I_1.nFresh + 1) u2 with h | h | h
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := no_overlap hes hl _ h hf1 hf2
      have := same_consumer hl hc he1 h1c hu1
      omega
    · subst h
      rw [hf1] at hf2
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_I.injEq] at hf2
      exact hne (hm1.trans ((pair2 hf2.2.2.2.1).2.trans hm2.symm))
    · obtain ⟨c, rc, hc, h2c, hcu⟩ := no_overlap hes hl _ h hf2 hf1
      have := same_consumer hl hc he2 h2c hu2
      omega

end ISO_IEC9798_3_3_Modified
