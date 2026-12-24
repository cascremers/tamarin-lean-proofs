/-
  Beyond Tamarin (improvement item 20, D267): `Key_UsageImpliesInitialization`, `IV_Uniqueness` and
  `Counter_Monotonicity` of `examples/csf26-ac/multiset-UD/csf19-wrapping/siv.spthy`, the copy of
  `csf19-wrapping/siv` whose multiset is the user-defined AC symbol `add`, on which Tamarin times out
  within the corpus's limits (`results/replay.tsv` status `tamarin-timeout`; it verifies them for the
  builtin original). The proof of `Distribution/examples/csf19_wrapping/siv/Csf19SivProofs.lean` ported
  (`scripts/port_ac_multiset.py`, design document §14 item 38, D204), adapted to the printed rules
  (`add('1', ctr)`) and the left-nested premise. Without hypotheses (D70); listed in
  the historical `beyond.tsv` inventory. The original's description follows.
-/
/-
  Design document §16 (D70, D71): `Key_UsageImpliesInitialization`, `IV_Uniqueness` and
  `Counter_Monotonicity` of `examples/csf19-wrapping/siv.spthy`, without hypotheses.

  Every rule that uses a key reads a stored `!Store(device, h, key, lvl)`, whose step logged
  `InitKey(device, key, h, lvl)`, earlier. The counters `DCtr(device, ctr)` of a device form a single
  chain of linear facts from its `Device` step (fresh `device`): no stored `DCtr(device, _)` lies
  between a fact and the step that consumes it (`no_overlap`), and every value is a union of ones,
  `U (n + 1)`, one more at each step. So later steps of a device hold larger counters (`grows`,
  `le_val`): the initialisation vectors `<…, device, ctr>` of two steps differ, and a later
  `DCtrIs` value is an earlier one plus a union of ones, normal as the guards require (D71).
-/
import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.siv.Theory
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace PKCS11_siv

#tamarin_disjointness

/-! ## Unions of ones -/

/-- `'1' + … + '1'` with `k` ones, in normal form. -/
def U (k : Nat) : Bytes := (mkUnionN "add") (List.replicate k (pub "1"))

theorem app_union (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN sig_multiset sig_dh sig_xor sig_ac rfl (by decide) args

theorem one_args : (unionArgsN "add") (pub "1") = [pub "1"] :=
  unionArgsN_of_none (view_none_of_pub bytes_disjoint (isPub_pub "1"))

theorem flat_ones (k : Nat) : (List.replicate k (pub "1")).flatMap (unionArgsN "add") = List.replicate k (pub "1") := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ih, one_args]; rfl

theorem sort_ones (k : Nat) :
    (List.replicate k (pub "1")).mergeSort (fun a b => compare a b != .gt) = List.replicate k (pub "1") := by
  have hp := List.mergeSort_perm (List.replicate k (pub "1")) (fun a b => compare a b != .gt)
  exact List.eq_replicate_iff.2 ⟨by rw [hp.length_eq]; simp,
    fun b hb => List.eq_of_mem_replicate (hp.subset hb)⟩

theorem U_args (k : Nat) : (unionArgsN "add") (U k) = List.replicate k (pub "1") := by
  unfold U mkUnionN
  rw [flat_ones, sort_ones]
  rcases k with _ | _ | k
  · exact unionArgsN_self []
  · exact one_args
  · exact unionArgsN_self _

theorem U_add (a b : Nat) : (mkUnionN "add") [U a, U b] = U (a + b) := by
  have h : [U a, U b].flatMap (unionArgsN "add") = (List.replicate (a + b) (pub "1")).flatMap (unionArgsN "add") := by
    rw [flat_ones, ← List.replicate_append_replicate]
    simp [U_args]
  show (mkUnionN "add") [U a, U b] = (mkUnionN "add") (List.replicate (a + b) (pub "1"))
  unfold mkUnionN
  rw [h]

theorem U_one : U 1 = pub "1" := by
  unfold U mkUnionN
  rw [flat_ones, sort_ones]
  rfl

theorem U_inj {a b : Nat} (h : U a = U b) : a = b := by
  have := congrArg (fun x => ((unionArgsN "add") x).length) h
  simpa [U_args] using this

theorem U_normal (k : Nat) : IsNormal sig (U (k + 1)) := by
  induction k with
  | zero => rw [U_one]; exact .pub _ (isPub_pub "1")
  | succ k ih =>
    have e : U (k + 1 + 1) = add(U (k + 1), U 1) := by rw [app_union, U_add]
    rw [e]
    refine .app "add" [U (k + 1), U 1] (by simp only [List.length_cons, List.length_nil]; decide) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ih
    · rw [U_one]; exact .pub _ (isPub_pub "1")

theorem tuple_cons' (x y : Bytes) (rest : List Bytes) :
    tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple_tail {x x' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
    (h : tuple sig (x :: r) = tuple sig (x' :: r')) : x = x' ∧ tuple sig r = tuple sig r' := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨y', ys', rfl⟩ := List.exists_cons_of_ne_nil hr'
  rw [tuple_cons', tuple_cons'] at h
  simpa using (node_inj h).2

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

/-! ## Origins -/

section

variable {es : List (Entry Fact Action)}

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

theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

theorem st_ne_ev {u p : Nat} {f : LFact Fact} {ri : RuleInstance Action} (hu : es[u]? = some (Entry.st f))
    (hp : es[p]? = some (Entry.ev ri)) : u ≠ p := by
  intro h; rw [h, hp] at hu; cases hu

/-- **A stored key's initialisation**: the step that stored `!Store(d, h, k, l)` logged
    `InitKey(d, k, h, l)`, earlier. -/
theorem store_init (hes : ReachableE rules es) {t : Nat} {d h k l : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Store d h k l)))) :
    ∃ j, j < t ∧ ActionAt (build es) j (LAction.user (Action.InitKey d k h l)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [One, Suc, Device, Key, SharedKey, Encrypt, Wrap, Decrypt, Unwrap, Derive] at hm; done)
  · simp only [Key, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Store.injEq] at hf
      refine ⟨pre.length + Key.nFresh, by omega, ?_⟩
      rw [← hf.1, ← hf.2.1, ← hf.2.2.1, ← hf.2.2.2]
      exact act_of_step hstep (by simp [Key])
  · simp only [SharedKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Store.injEq] at hf
      refine ⟨pre.length + SharedKey.nFresh, by omega, ?_⟩
      rw [← hf.1, ← hf.2.1, ← hf.2.2.1, ← hf.2.2.2]
      exact act_of_step hstep (by simp [SharedKey])
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Store.injEq] at hf
      refine ⟨pre.length + SharedKey.nFresh, by omega, ?_⟩
      rw [← hf.1, ← hf.2.1, ← hf.2.2.1, ← hf.2.2.2]
      exact act_of_step hstep (by simp [SharedKey])
  · simp only [Unwrap, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Store.injEq] at hf
      refine ⟨pre.length + Unwrap.nFresh, by omega, ?_⟩
      rw [← hf.1, ← hf.2.1, ← hf.2.2.1, ← hf.2.2.2]
      exact act_of_step hstep (by simp [Unwrap])
  · simp only [Derive, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Store.injEq] at hf
      refine ⟨pre.length + Derive.nFresh, by omega, ?_⟩
      rw [← hf.1, ← hf.2.1, ← hf.2.2.1, ← hf.2.2.2]
      exact act_of_step hstep (by simp [Derive])

theorem enc_prem {pre : List (Entry Fact Action)} {σ : Encrypt.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Encrypt σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.DCtr σ.device σ.ctr))) ∧
      (Encrypt.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [Encrypt] using this
  match hs, hln with
  | [a, b, c, u, e], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [Encrypt]))
    simp only [Encrypt, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Encrypt, Prem.isLinear], hlt⟩

theorem wrap_prem {pre : List (Entry Fact Action)} {σ : Wrap.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Wrap σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.DCtr σ.device σ.ctr))) ∧
      (Wrap.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [Wrap] using this
  match hs, hln with
  | [a, b, c, d', u], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 4) (by simp [Wrap]))
    simp only [Wrap, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Wrap, Prem.isLinear], hlt⟩

/-- A stored counter: from its device's `Device` step, or one more than the counter that a step consumed. -/
theorem dctr_origin (hes : ReachableE rules es) {t : Nat} {d v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.DCtr d v)))) :
    (∃ (q : List (Entry Fact Action)) (σq : Device.Vars) (hsq : List Nat), StepAt rules es q Device σq hsq ∧
      d = freshValue q.length ∧ v = pub "1" ∧ t = q.length + 3) ∨
    (∃ (p w : Nat) (ri : RuleInstance Action) (x : Bytes), es[p]? = some (.ev ri) ∧ ri.linear[0]? = some w ∧
      es[w]? = some (.st (.user (Fact.DCtr d x))) ∧ w < p ∧ v = add(pub "1", x) ∧ t = p + 1) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [One, Suc, Device, Key, SharedKey, Encrypt, Wrap, Decrypt, Unwrap, Derive] at hm; done)
  · simp only [Device, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.DCtr.injEq] at hf
      refine .inl ⟨pre, σ, hs, hstep, ?_, hf.2.symm, by simp [Device]⟩
      (rw [← hf.1]; try dsimp only [Device.device]; rw [freshVec_get pre.length 1 0 (by decide)])
      simp
  · simp only [Encrypt, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.DCtr.injEq] at hf
      obtain ⟨w, hw, hlw, hwlt⟩ := enc_prem hstep
      have h0 : Encrypt.nFresh = 0 := rfl
      exact .inr ⟨pre.length + Encrypt.nFresh, w, _, σ.ctr, hstep.event, hlw, by rw [← hf.1]; exact hw,
        by omega, hf.2.symm, by omega⟩
  · simp only [Wrap, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.DCtr.injEq] at hf
      obtain ⟨w, hw, hlw, hwlt⟩ := wrap_prem hstep
      have h0 : Wrap.nFresh = 0 := rfl
      exact .inr ⟨pre.length + Wrap.nFresh, w, _, σ.ctr, hstep.event, hlw, by rw [← hf.1]; exact hw,
        by omega, hf.2.symm, by omega⟩

/-- Every stored counter is a union of ones. -/
theorem dctr_val (hes : ReachableE rules es) : ∀ t : Nat, ∀ {d v : Bytes},
    es[t]? = some (.st (.user (Fact.DCtr d v))) → ∃ n, v = U (n + 1) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro d v ht
  rcases dctr_origin hes ht with ⟨q, σq, hsq, hq, -, rfl, -⟩ | ⟨p, w, ri, x, -, -, hw, hwp, rfl, rfl⟩
  · exact ⟨0, U_one.symm⟩
  · obtain ⟨k, rfl⟩ := ih w (by omega) hw
    exact ⟨k + 1, by rw [app_union, ← U_one, U_add]; congr 1; omega⟩

/-- Every stored counter of `d` comes from the `Device` step of the fresh `d`, earlier. -/
theorem dctr_root (hes : ReachableE rules es) : ∀ t : Nat, ∀ {d v : Bytes},
    es[t]? = some (.st (.user (Fact.DCtr d v))) →
    ∃ (q : List (Entry Fact Action)) (σq : Device.Vars) (hsq : List Nat), StepAt rules es q Device σq hsq ∧
      d = freshValue q.length ∧ q.length + 3 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro d v ht
  rcases dctr_origin hes ht with ⟨q, σq, hsq, hq, hd, -, rfl⟩ | ⟨p, w, ri, x, -, -, hw, hwp, -, rfl⟩
  · exact ⟨q, σq, hsq, hq, hd, Nat.le_refl _⟩
  · obtain ⟨q, σq, hsq, hq, hd, hle⟩ := ih w (by omega) hw
    exact ⟨q, σq, hsq, hq, hd, by omega⟩

/-- **One chain per device**: no stored `DCtr(d, _)` lies between a counter of `d` and the step
    that consumes it. -/
theorem no_overlap (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {d v : Bytes},
    es[t]? = some (.st (.user (Fact.DCtr d v))) →
    ∀ {p : Nat} {ri : RuleInstance Action} {u : Nat} {x : Bytes}, es[p]? = some (.ev ri) →
      ri.linear[0]? = some u → es[u]? = some (.st (.user (Fact.DCtr d x))) → u < t → t < p → False := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro d v ht p ri u x hp hlu hu hut htp
  rcases dctr_origin hes ht with ⟨q, σq, hsq, hq, hd, -, rfl⟩ | ⟨p0, w, ri0, x0, hp0, hlw, hw, hwp, -, rfl⟩
  · obtain ⟨q', σq', hsq', hq', hd', hle⟩ := dctr_root hes u hu
    have := (freshValue_inj₂ (hd.symm.trans hd')).1
    omega
  · have hne := st_ne_ev hu hp0
    rcases Nat.lt_trichotomy w u with hwu | rfl | huw
    · exact ih u (by omega) hu hp0 hlw hw hwu (by omega)
    · have := (hl _ _ 0 0 _ _ _ hp0 hp hlw hlu).1
      omega
    · exact ih w (by omega) hw hp hlu hu huw (by omega)

/-- **Counters grow**: a step of `d` before a stored `DCtr(d, U (n + 1))` consumed fewer ones. -/
theorem grows (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {d : Bytes} {n : Nat},
    es[t]? = some (.st (.user (Fact.DCtr d (U (n + 1))))) →
    ∀ {p : Nat} {ri : RuleInstance Action} {u m : Nat}, es[p]? = some (.ev ri) → ri.linear[0]? = some u →
      es[u]? = some (.st (.user (Fact.DCtr d (U (m + 1))))) → u < p → p < t → m < n := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro d n ht p ri u m hp hlu hu hup hpt
  rcases dctr_origin hes ht with ⟨q, σq, hsq, hq, hd, -, rfl⟩ | ⟨p0, w, ri0, x0, hp0, hlw, hw, hwp, hv, rfl⟩
  · obtain ⟨q', σq', hsq', hq', hd', hle⟩ := dctr_root hes u hu
    have := (freshValue_inj₂ (hd.symm.trans hd')).1
    omega
  · obtain ⟨k, rfl⟩ := dctr_val hes w hw
    have hn : n = k + 1 := by
      rw [app_union, ← U_one, U_add] at hv
      have := U_inj hv
      omega
    rcases Nat.lt_or_ge p p0 with hlt | hge
    · rcases Nat.lt_trichotomy u w with huw | rfl | hwu
      · rcases Nat.lt_or_ge p w with hpw | hwp'
        · have := ih w (by omega) hw hp hlu hu hup hpw
          omega
        · exfalso
          have hne := st_ne_ev hw hp
          exact no_overlap hes hl w hw hp hlu hu huw (by omega)
      · exfalso
        have := (hl _ _ 0 0 _ _ _ hp hp0 hlu hlw).1
        omega
      · exfalso
        exact no_overlap hes hl u hu hp0 hlw hw hwu (by omega)
    · obtain rfl : p = p0 := by omega
      rw [hp0] at hp
      have hri : ri0 = ri := by simpa using hp
      subst hri
      rw [hlw] at hlu
      obtain rfl : w = u := Option.some.inj hlu
      rw [hw] at hu
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.DCtr.injEq] at hu
      have := U_inj hu.2
      omega

/-- Of two stored counters of `d`, the later holds at least as many ones. -/
theorem le_val (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {d : Bytes} {n t' n' : Nat},
    es[t]? = some (.st (.user (Fact.DCtr d (U (n + 1))))) →
    es[t']? = some (.st (.user (Fact.DCtr d (U (n' + 1))))) → t' ≤ t → n' ≤ n := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro d n t' n' ht ht' hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rw [ht] at ht'
    simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.DCtr.injEq] at ht'
    have := U_inj ht'.2
    omega
  · rcases dctr_origin hes ht with ⟨q, σq, hsq, hq, hd, -, rfl⟩ | ⟨p0, w, ri0, x0, hp0, hlw, hw, hwp, hv, rfl⟩
    · obtain ⟨q', σq', hsq', hq', hd', hle'⟩ := dctr_root hes t' ht'
      have := (freshValue_inj₂ (hd.symm.trans hd')).1
      omega
    · obtain ⟨k, rfl⟩ := dctr_val hes w hw
      have hn : n = k + 1 := by
        rw [app_union, ← U_one, U_add] at hv
        have := U_inj hv
        omega
      rcases Nat.lt_or_ge w t' with hwt | htw
      · exfalso
        have hne := st_ne_ev ht' hp0
        exact no_overlap hes hl t' ht' hp0 hlw hw hwt (by omega)
      · have := ih w (by omega) hw ht' htw
        omega

/-- A step that logs `IV(iv)`: the counter it consumes, in `iv`. -/
theorem iv_step (hes : ReachableE rules es) {iv : Bytes} {t : Nat}
    (h : ActionAt (build es) t (LAction.user (Action.IV iv))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (d x : Bytes), es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
      es[u]? = some (.st (.user (Fact.DCtr d x))) ∧ u < t ∧ ∃ a b, iv = ⟪a, b, d, x⟫ := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [One, Suc, Device, Key, SharedKey, Encrypt, Wrap, Decrypt, Unwrap, Derive] at hm; done)
  · simp only [Encrypt, List.mem_cons, List.not_mem_nil, or_false, Action.IV.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, hult⟩ := enc_prem hst
    refine ⟨_, u, σ.device, σ.ctr, hst.event, hlu, hu, by simp only [Encrypt]; omega, ?_⟩
    exact ⟨_, _, hm⟩
  · simp only [Wrap, List.mem_cons, List.not_mem_nil, or_false, Action.IV.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, hult⟩ := wrap_prem hst
    refine ⟨_, u, σ.device, σ.ctr, hst.event, hlu, hu, by simp only [Wrap]; omega, ?_⟩
    exact ⟨_, _, hm⟩

/-- A step that logs `DCtrIs(d, c)`: it stores `DCtr(d, c)` right after its event (after its
    `!Device` fact for `Device`). -/
theorem dctris_step (hes : ReachableE rules es) {d c : Bytes} {t : Nat}
    (h : ActionAt (build es) t (LAction.user (Action.DCtrIs d c))) :
    (∃ (q : List (Entry Fact Action)) (σq : Device.Vars) (hsq : List Nat), StepAt rules es q Device σq hsq ∧
      d = freshValue q.length ∧ c = pub "1" ∧ t = q.length + 1 ∧
      (∀ ri : RuleInstance Action, es[t + 1]? ≠ some (.ev ri)) ∧
      es[t + 2]? = some (.st (.user (Fact.DCtr d c)))) ∨
    (∃ (ri : RuleInstance Action) (u : Nat) (x : Bytes), es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
      es[u]? = some (.st (.user (Fact.DCtr d x))) ∧ u < t ∧ c = add(pub "1", x) ∧
      es[t + 1]? = some (.st (.user (Fact.DCtr d c)))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [One, Suc, Device, Key, SharedKey, Encrypt, Wrap, Decrypt, Unwrap, Derive] at hm; done)
  · simp only [Device, List.mem_cons, List.not_mem_nil, or_false, Action.DCtrIs.injEq, reduceCtorEq, false_or] at hm
    have e0 := hst.conc 0 (by simp [Device])
    have e1 := hst.conc 1 (by simp [Device])
    have hd : d = freshValue pre.length := by
      (rw [hm.1]; try dsimp only [Device.device]; rw [freshVec_get pre.length 1 0 (by decide)]); simp
    refine .inl ⟨pre, σ, hs, hst, hd, hm.2, by simp [Device], ?_, ?_⟩
    · intro ri hri
      rw [show pre.length + Device.nFresh + 1 = pre.length + Device.nFresh + 1 + 0 by omega, e0] at hri
      cases hri
    · rw [show pre.length + Device.nFresh + 2 = pre.length + Device.nFresh + 1 + 1 by omega, e1]
      simp only [Device, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hm.1, hm.2]
  · simp only [Encrypt, List.mem_cons, List.not_mem_nil, or_false, Action.DCtrIs.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, hult⟩ := enc_prem hst
    have e0 := hst.conc 0 (by simp [Encrypt])
    refine .inr ⟨_, u, σ.ctr, hst.event, hlu, by rw [hm.1]; exact hu, by simp only [Encrypt]; omega, hm.2, ?_⟩
    rw [show pre.length + Encrypt.nFresh + 1 = pre.length + Encrypt.nFresh + 1 + 0 by omega, e0]
    simp only [Encrypt, List.getElem_cons_zero]
    rw [hm.1, hm.2]
  · simp only [Wrap, List.mem_cons, List.not_mem_nil, or_false, Action.DCtrIs.injEq, reduceCtorEq, false_or] at hm
    obtain ⟨u, hu, hlu, hult⟩ := wrap_prem hst
    have e0 := hst.conc 0 (by simp [Wrap])
    refine .inr ⟨_, u, σ.ctr, hst.event, hlu, by rw [hm.1]; exact hu, by simp only [Wrap]; omega, hm.2, ?_⟩
    rw [show pre.length + Wrap.nFresh + 1 = pre.length + Wrap.nFresh + 1 + 0 by omega, e0]
    simp only [Wrap, List.getElem_cons_zero]
    rw [hm.1, hm.2]

end

/-! ## The lemmas -/

theorem Key_UsageImpliesInitialization_proof : Key_UsageImpliesInitialization := by
  rintro tr h - - d k l hh u hu
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hu
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [One, Suc, Device, Key, SharedKey, Encrypt, Wrap, Decrypt, Unwrap, Derive] at hm; done)
  · simp only [Encrypt, List.mem_cons, List.not_mem_nil, or_false, Action.UseKey.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨t, htlt, ht⟩ := prem_get hst 2 (by simp [Encrypt])
    simp only [Encrypt, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨j, hjt, hj⟩ := store_init hes ht
    refine ⟨j, ?_, by simp only [Encrypt]; omega⟩
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; exact hj
  · simp only [Wrap, List.mem_cons, List.not_mem_nil, or_false, Action.UseKey.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨t, htlt, ht⟩ := prem_get hst 2 (by simp [Wrap])
    simp only [Wrap, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨j, hjt, hj⟩ := store_init hes ht
    refine ⟨j, ?_, by simp only [Wrap]; omega⟩
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; exact hj
  · simp only [Decrypt, List.mem_cons, List.not_mem_nil, or_false, Action.UseKey.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨t, htlt, ht⟩ := prem_get hst 1 (by simp [Decrypt])
    simp only [Decrypt, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨j, hjt, hj⟩ := store_init hes ht
    refine ⟨j, ?_, by simp only [Decrypt]; omega⟩
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; exact hj
  · simp only [Unwrap, List.mem_cons, List.not_mem_nil, or_false, Action.UseKey.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨t, htlt, ht⟩ := prem_get hst 2 (by simp [Unwrap])
    simp only [Unwrap, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨j, hjt, hj⟩ := store_init hes ht
    refine ⟨j, ?_, by simp only [Unwrap]; omega⟩
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; exact hj
  · simp only [Derive, List.mem_cons, List.not_mem_nil, or_false, Action.UseKey.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨t, htlt, ht⟩ := prem_get hst 1 (by simp [Derive])
    simp only [Derive, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨j, hjt, hj⟩ := store_init hes ht
    refine ⟨j, ?_, by simp only [Derive]; omega⟩
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; exact hj

theorem IV_Uniqueness_proof : IV_Uniqueness := by
  rintro tr h hlin - iv b l ⟨hb, hl'⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨rib, ub, db, xb, hevb, hlub, hub, hublt, hivb⟩ := iv_step hes hb
  obtain ⟨ril, ul, dl, xl, hevl, hlul, hul, hullt, hivl⟩ := iv_step hes hl'
  obtain ⟨a1, b1, hivb⟩ := hivb
  obtain ⟨a2, b2, hivl⟩ := hivl
  have e := tuple_inj' (by simp) (hivb.symm.trans hivl)
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨-, -, hd, hx⟩ := e
  subst hd hx
  obtain ⟨m, rfl⟩ := dctr_val hes ub hub
  rcases Nat.lt_trichotomy ub ul with h1 | rfl | h2
  · exfalso
    rcases Nat.lt_or_ge b ul with h3 | h3
    · have := grows hes hl ul hul hevb hlub hub hublt h3
      omega
    · have hne := st_ne_ev hul hevb
      exact no_overlap hes hl ul hul hevb hlub hub h1 (by omega)
  · exact ((hl _ _ 0 0 _ _ _ hevb hevl hlub hlul).1).symm
  · exfalso
    rcases Nat.lt_or_ge l ub with h3 | h3
    · have := grows hes hl ub hub hevl hlul hul hullt h3
      omega
    · have hne := st_ne_ev hub hevl
      exact no_overlap hes hl ub hub hevl hlul hul h2 (by omega)

theorem Counter_Monotonicity_proof : Counter_Monotonicity := by
  rintro tr h hlin - d c - C b l ⟨⟨hb, hl'⟩, hbl⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- the counter that the step at `b` stores, before the next event
  obtain ⟨fb, hfb, hbfb, hnev⟩ : ∃ fb, es[fb]? = some (.st (.user (Fact.DCtr d c))) ∧ b < fb ∧
      ∀ p, b < p → p ≤ fb → ∀ ri : RuleInstance Action, es[p]? ≠ some (.ev ri) := by
    rcases dctris_step hes hb with ⟨q, σq, hsq, hq, -, -, -, hnev1, hf2⟩ | ⟨ri, u, x, -, -, -, -, -, hf1⟩
    · refine ⟨b + 2, hf2, by omega, ?_⟩
      intro p h1 h2 ri hp
      rcases (show p = b + 1 ∨ p = b + 2 by omega) with rfl | rfl
      · exact hnev1 ri hp
      · rw [hf2] at hp; cases hp
    · refine ⟨b + 1, hf1, by omega, ?_⟩
      intro p h1 h2 ri hp
      obtain rfl : p = b + 1 := by omega
      rw [hf1] at hp; cases hp
  obtain ⟨a, rfl⟩ := dctr_val hes fb hfb
  rcases dctris_step hes hl' with ⟨q, σq, hsq, hq, hd, -, hlq, -, -⟩ | ⟨ril, ul, xl, hevl, hlul, hul, hullt, hC, -⟩
  · exfalso
    obtain ⟨q', σq', hsq', hq', hd', hle⟩ := dctr_root hes fb hfb
    have := (freshValue_inj₂ (hd.symm.trans hd')).1
    have hev : es[l]? = some (.ev (Device.instAt σq hsq q.length)) := by rw [hlq]; exact hq.event
    have hfbl : fb < l := by
      rcases Nat.lt_or_ge fb l with h1 | h1
      · exact h1
      · exact absurd hev (hnev l hbl h1 _)
    omega
  · obtain ⟨k, rfl⟩ := dctr_val hes ul hul
    have hfbl : fb < l := by
      rcases Nat.lt_or_ge fb l with h1 | h1
      · exact h1
      · exact absurd hevl (hnev l hbl h1 _)
    rcases Nat.lt_or_ge ul fb with h1 | h2
    · exfalso
      exact no_overlap hes hl fb hfb hevl hlul hul h1 hfbl
    · have hak := le_val hes hl ul hul hfb h2
      obtain ⟨e, he⟩ : ∃ e, k + 1 - a = e + 1 := ⟨k - a, by omega⟩
      refine ⟨U (e + 1), U_normal e, ?_⟩
      rw [hC, app_union, app_union, ← U_one, U_add, U_add]
      congr 1
      omega

end PKCS11_siv
