/-
  Design document §14 item 38 (D204): the proof of `Distribution/examples/csf18_alethea/alethea_selectionphase_malS/Proofs.lean` ported to
  `examples/csf26-ac/multiset-UD/csf18-alethea/alethea_selectionphase_malS.spthy`, the copy whose multiset union is the user-defined AC symbol `add`
  (`add/2 [AC]`, element destructor `unionUD`). `x + y`, `mkUnion`, `unionArgs` and `UGood` become
  `add(x, y)`, `mkUnionN "add"`, `unionArgsN "add"` and `UGoodN "add"` (`TamarinDyLean/ProtocolProofs/ACMultiset.lean`:
  `add` is normalised as the builtin union), and Tamarin printed the copy's statements with their
  conjunctions nested to the left and some AC arguments in another order. Made by
  `scripts/port_ac_multiset.py` and adapted by hand. The original's description follows.
-/
/-
  Design document §16 (D70, D71): `universalVerifiability_sel`, `individualVerifiability_votercode`,
  `individualVerifiability_sel` and `establishedIK` of `examples/csf18-alethea/alethea_selectionphase_malS.spthy`
  (malicious server), without hypotheses.

  The voters and the auditor read the board over the authentic channel: what is sent with tag `'ys'`
  comes from `BB_2`, which logs `BB_Ys` of the same list, and with tag `'ySG'` from `BB_8`, which logs
  `BB_YSG` (the environment sends constants); the auditor's states put its board at `'BB'`. The voter's
  code `yD` comes over the secure channel from its device `D_4`, so `yD = h(<H, x>)`; a device has a
  single `D_4` step (its state comes from the single `Setup` and is linear), so its `Commit` has the same
  `x`. The witnesses below `+` are the voter's own values, normal by the lemmas' guards (D71).
-/
import Distribution.examples.csf26_ac.multiset_UD.csf18_alethea.alethea_selectionphase_malS.ACAletheaSelMalS
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace alethea_selectionphase_malS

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
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 7),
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
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
  simp only [ChanIn_A, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_A, List.getElem_cons_zero, Fact.In_A.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_A])
    simp only [ChanIn_A, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_A ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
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
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
  simp only [ChanIn_S, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_S, List.getElem_cons_zero, Fact.In_S.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_S])
    simp only [ChanIn_S, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_S ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
    simp only [ChanOut_S, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_S, List.getElem_cons_zero, Fact.Sec.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_S])
      simp only [ChanOut_S, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2.1, hf.2.2, hf'.1, hf'.2.1, hf'.2.2]
      exact ⟨t2, ht2⟩

theorem setup_unique (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)} {σ σ' : Setup.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p Setup σ hs) (h' : StepAt rules es p' Setup σ' hs') :
    p.length = p'.length := by
  have e1 := act_of_step h (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step h' (a := Action.Setup) (by simp [Setup])
  have := hos _ _ ⟨e1, e2⟩
  simp only [Setup] at this
  omega

/-- The auditor's board is `'BB'` (its state `AgSt_A0` is `Setup`'s). -/
theorem a3_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_3.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_3 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_3])
  simp only [A_3, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
  match k, hk with
  | 4, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_A0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ => simp [Setup] at hf

theorem a9_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_9.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_9 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_9])
  simp only [A_9, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ3, hs3, k, hk, hq, hf⟩ := only_rule_fact hes A_3 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
  simp only [A_3, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [A_3, List.getElem_cons_zero, Fact.AgSt_A3.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq, and_true, true_and] at e
    exact e.2.1.trans (a3_board hes hq)

/-- **The voter's code**: from its device, `h(<H, x>)`. -/
theorem yd_origin (hes : ReachableE rules es) {t : Nat} {D H y : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_S D H y)))) :
    ∃ (pd : List (Entry Fact Action)) (σd : D_4.Vars) (hsd : List Nat), StepAt rules es pd D_4 σd hsd ∧
      D = σd.D ∧ H = σd.H ∧ y = h(⟪σd.H, σd.x⟫) := by
  obtain ⟨t', ht'⟩ := inS_outS hes ht
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes D_4 ht' (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
  simp only [D_4, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [D_4, List.getElem_cons_zero, Fact.Out_S.injEq] at hf
    exact ⟨q, σ, hsq, hq, hf.1, hf.2.1, hf.2.2⟩

theorem d4_state {pre : List (Entry Fact Action)} {σ : D_4.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre D_4 σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_D0 σ.D ⟪σ.skD, σ.S, σ.H⟫))) ∧
      (D_4.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [D_4] using this
  match hs, hln with
  | [t, t1], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [D_4]))
    simp only [D_4, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, D_4, Prem.isLinear]⟩

/-- A device's state from `Setup`: `'D1'` at index 0 or `'D2'` at index 1. -/
theorem d4_index (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : D_4.Vars} {hs : List Nat}
    (h : StepAt rules es pre D_4 σ hs) :
    ∃ (q : List (Entry Fact Action)) (σq : Setup.Vars) (hsq : List Nat) (k : Nat) (t : Nat),
      StepAt rules es q Setup σq hsq ∧ t = q.length + Setup.nFresh + 1 + k ∧
      (D_4.instAt σ hs pre.length).linear[0]? = some t ∧
      ((k = 0 ∧ σ.D = pub "D1") ∨ (k = 1 ∧ σ.D = pub "D2")) := by
  obtain ⟨t, ht, hlt⟩ := d4_state h
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm)
  refine ⟨q, σq, hsq, k, _, hq, rfl, hlt, ?_⟩
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    exact .inl ⟨rfl, hf.1⟩
  | 1, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    exact .inr ⟨rfl, hf.1⟩
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [Setup] at hf

/-- **One `D_4` step per device**: it consumes the device's state from the single `Setup`. -/
theorem d4_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : D_4.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p D_4 σ hs) (h' : StepAt rules es p' D_4 σ' hs') (hD : σ.D = σ'.D) :
    p.length = p'.length := by
  obtain ⟨q, σq, hsq, k, t, hq, rfl, hlt, e1⟩ := d4_index hes h
  obtain ⟨q', σq', hsq', k', t', hq', rfl, hlt', e2⟩ := d4_index hes h'
  have hkk : k = k' := by
    rcases e1 with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases e2 with ⟨rfl, e'⟩ | ⟨rfl, e'⟩
    all_goals first | rfl | (rw [hD, e'] at e; exact absurd (pub_eq_pub.1 e) (by decide))
  subst hkk
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [D_4] at this
  omega

theorem d4_x (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : D_4.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p D_4 σ hs) (h' : StepAt rules es p' D_4 σ' hs') (hD : σ.D = σ'.D) : σ.x = σ'.x := by
  have e := h.conc_eq h' (d4_unique hes hl hos h h' hD) 0 (by simp [D_4]) (by simp [D_4])
  simp only [D_4, List.getElem_cons_zero, Fact.Out_S.injEq] at e
  have e3 := e.2.2
  rw [TamarinDyLean.app_of_freeSym sig (f := "h") (by decide), TamarinDyLean.app_of_freeSym sig (f := "h") (by decide)] at e3
  have e4 := (node_inj e3).2
  simp only [List.cons.injEq, and_true] at e4
  exact (tuple2_inj e4).2

/-- **What is sent with tag `'ys'`** comes from `BB_2`, which logs `BB_Ys`. -/
theorem ys_posted (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X ⟪pub "ys", u⟫)))) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.BB_Ys X (pub "ys") u)) := by
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht'
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm; done)
  all_goals simp only [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Fact.Out_A.injEq,
    reduceCtorEq, false_or] at hm
  all_goals first
    | exact absurd (pub_eq_pub.1 (tuple_head' hm.2)) (by decide)
    | exact absurd hm.2 tuple_ne_pub
    | exact ⟨pre.length + BB_2.nFresh, by
        have e := act_of_step hstep (a := Action.BB_Ys σ.BB (pub "ys")
          add(⟪σ.y1, σ.no1⟫, ⟪σ.y2, σ.no2⟫)) (by simp [BB_2])
        rw [hm.1, (tag_eq hm.2).2]; exact e⟩

/-- **What is sent with tag `'ySG'`** comes from `BB_8`, which logs `BB_YSG`. -/
theorem ysg_posted (hes : ReachableE rules es) {t : Nat} {X s : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X ⟪pub "ySG", s⟫)))) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.BB_YSG X ⟪pub "ySG", s⟫)) := by
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht'
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm; done)
  all_goals simp only [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Fact.Out_A.injEq,
    reduceCtorEq, false_or] at hm
  all_goals first
    | exact absurd (pub_eq_pub.1 (tuple_head' hm.2)) (by decide)
    | exact absurd hm.2 tuple_ne_pub
    | exact ⟨pre.length + BB_8.nFresh, by
        have e := act_of_step hstep (a := Action.BB_YSG σ.BB ⟪pub "ySG", σ.ySG⟫) (by simp [BB_8])
        rw [hm.1, hm.2]; exact e⟩

end

/-! ## The lemmas -/

theorem universalVerifiability_sel_proof : universalVerifiability_sel := by
  rintro tr h hlin hR a1 a2 a3 S A y1 - no1 - y2 - no2 - E ⟨⟨h1, -⟩, h3⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p3, r3, σ3, hs3, hst3, rfl, hm3⟩ := step_of hes h1
  rcases mem_rules hst3.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm3; done)
  simp only [A_3, List.mem_singleton, Action.Learn_A_Ys.injEq] at hm3
  obtain ⟨t1, -, ht1⟩ := prem_get hst3 1 (by simp [A_3])
  simp only [A_3, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨b1, hb1⟩ := ys_posted hes ht1
  obtain ⟨p9, r9, σ9, hs9, hst9, rfl, hm9⟩ := step_of hes h3
  rcases mem_rules hst9.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm9; done)
  simp only [A_9, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_ySG.injEq, reduceCtorEq, false_or] at hm9
  obtain ⟨t2, -, ht2⟩ := prem_get hst9 2 (by simp [A_9])
  simp only [A_9, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht2
  obtain ⟨b2, hb2⟩ := ysg_posted hes ht2
  refine ⟨σ3.BB, b1, b2, ?_, ?_⟩
  · rw [(tag_eq hm3.2.2).2]; exact hb1
  · rw [hm9.2.2, a3_board hes hst3, ← a9_board hes hst9]; exact hb2

theorem individualVerifiability_votercode_proof : individualVerifiability_votercode := by
  rintro tr h hlin hR H D yD - h1 S yOther hyO h2 no1 hno1 noOther hnoO ⟨e1, e2⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p5, r5, σ5, hs5, hst5, rfl, hm5⟩ := step_of hes e1
  rcases mem_rules hst5.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm5; done)
  simp only [H_5, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_H_yD.injEq, reduceCtorEq, false_or] at hm5
  obtain ⟨t1, -, ht1⟩ := prem_get hst5 1 (by simp [H_5])
  simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨pd, σd, hsd, hstd, -, hH, hy⟩ := yd_origin hes ht1
  obtain ⟨p5', r5', σ5', hs5', hst5', rfl, hm5'⟩ := step_of hes e2
  rcases mem_rules hst5'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm5'; done)
  simp only [H_5, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_H_Ys.injEq, reduceCtorEq, false_or] at hm5'
  obtain ⟨t2, -, ht2⟩ := prem_get hst5' 2 (by simp [H_5])
  simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht2
  obtain ⟨b1, hb1⟩ := ys_posted hes ht2
  refine ⟨σd.x, σ5'.BB, no1, hno1, noOther, hnoO, yOther, hyO, b1, ?_, ?_⟩
  · have e : add(⟪yOther, noOther⟫, ⟪yD, no1⟫) = add(⟪yD, no1⟫, ⟪yOther, noOther⟫) := by
      rw [app_acN sig_multiset sig_dh sig_xor sig_ac rfl (by decide), app_acN sig_multiset sig_dh sig_xor sig_ac rfl (by decide), mkUnionN_comm]
    rw [e, (tag_eq hm5'.2.2).2]; exact hb1
  · rw [hm5.1, hm5.2.2, hy, hH]

theorem individualVerifiability_sel_proof : individualVerifiability_sel := by
  rintro tr h hlin hR H D yD h1 S h2 ⟨e1, e2⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p5, r5, σ5, hs5, hst5, rfl, hm5⟩ := step_of hes e1
  rcases mem_rules hst5.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm5; done)
  simp only [H_5, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_H_yD.injEq, reduceCtorEq, false_or] at hm5
  obtain ⟨t1, -, ht1⟩ := prem_get hst5 1 (by simp [H_5])
  simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨pd, σd, hsd, hstd, -, hH, hy⟩ := yd_origin hes ht1
  obtain ⟨p9, r9, σ9, hs9, hst9, rfl, hm9⟩ := step_of hes e2
  rcases mem_rules hst9.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm9; done)
  simp only [H_9, List.mem_singleton, Action.Learn_H_ySG.injEq] at hm9
  obtain ⟨t2, -, ht2⟩ := prem_get hst9 1 (by simp [H_9])
  simp only [H_9, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht2
  obtain ⟨b1, hb1⟩ := ysg_posted hes ht2
  refine ⟨σd.x, σ9.BB, b1, ?_, ?_⟩
  · rw [hm9.2.2]; exact hb1
  · rw [hm5.1, hm5.2.2, hy, hH]

theorem establishedIK_proof : establishedIK := by
  rintro tr h hlin ⟨hos, -⟩ H - D yD - h1 h2 S no1 hno1 other hother d x - ⟨⟨e1, e2⟩, e3⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p5, r5, σ5, hs5, hst5, rfl, hm5⟩ := step_of hes e1
  rcases mem_rules hst5.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm5; done)
  simp only [H_5, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_H_yD.injEq, reduceCtorEq, false_or] at hm5
  obtain ⟨t1, -, ht1⟩ := prem_get hst5 1 (by simp [H_5])
  simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨pd, σd, hsd, hstd, hD, hH, hy⟩ := yd_origin hes ht1
  obtain ⟨pc, rc, σc, hsc, hstc, rfl, hmc⟩ := step_of hes e3
  rcases mem_rules hstc.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hmc; done)
  simp only [D_4, List.mem_cons, List.not_mem_nil, or_false, Action.Commit.injEq, reduceCtorEq, false_or] at hmc
  have hx : σc.x = σd.x := d4_x hes hl hos hstc hstd (by rw [← hmc.1, hm5.2.1, hD])
  obtain ⟨p5', r5', σ5', hs5', hst5', rfl, hm5'⟩ := step_of hes e2
  rcases mem_rules hst5'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, BB_2, A_3, D_4, H_5, environment_1, environment_2, BB_8, H_9, A_9] at hm5'; done)
  simp only [H_5, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_H_Ys.injEq, reduceCtorEq, false_or] at hm5'
  obtain ⟨t2, -, ht2⟩ := prem_get hst5' 2 (by simp [H_5])
  simp only [H_5, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht2
  obtain ⟨b1, hb1⟩ := ys_posted hes ht2
  refine ⟨σ5'.BB, b1, other, hother, no1, hno1, ?_⟩
  have hyx : h(⟪H, x⟫) = yD := by rw [hm5.2.2, hy, ← hH, ← hm5.1, hmc.2.2.2, hx]
  rw [hyx, (tag_eq hm5'.2.2).2]; exact hb1

end alethea_selectionphase_malS
