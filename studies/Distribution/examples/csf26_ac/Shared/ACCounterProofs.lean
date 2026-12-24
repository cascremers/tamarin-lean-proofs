/-
  Design document §14 item 38 (D204): the proof of `Distribution/examples/features/multiset/counter/MultisetCounterProofs.lean` ported to
  `examples/csf26-ac/multiset-UD/multiset/counter.spthy` (and its identical copy in `fast/`), the copy whose multiset union is the user-defined AC symbol `add`
  (`add/2 [AC]`, element destructor `unionUD`). `x + y`, `mkUnion`, `unionArgs` and `UGood` become
  `add(x, y)`, `mkUnionN "add"`, `unionArgsN "add"` and `UGoodN "add"` (`TamarinDyLean/ProtocolProofs/ACMultiset.lean`:
  `add` is normalised as the builtin union), and Tamarin printed the copy's statements with their
  conjunctions nested to the left and some AC arguments in another order. Made by
  `scripts/port_ac_multiset.py` and adapted by hand. The original's description follows.
-/
/-
  Design document §16 (D70, D71): `counter_start`, `counter_increases` and `counters_linear_order`
  of `examples/features/multiset/counter.spthy`, without hypotheses.

  `Create` stores `Counter(~s, '1')` for its fresh `~s`; `Inc` consumes `Counter(~s, x)` and stores
  `Counter(~s, x + '1')`. Every stored value is a union of ones, `U (n + 1)` in normal form. The
  facts of one `~s` form a single chain: no stored `Counter(s, _)` sits between a fact of `s` and
  the `Inc` step that consumes it (`no_overlap`; facts are linear, and the chain starts at the
  single `Create` step of the fresh `s`). So later `Inc` steps of `s` hold larger values (`grows`),
  and the difference is again a union of ones, normal as the lemmas' guards require (D71).
-/
import Distribution.examples.csf26_ac.Shared.ACCounter
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace counter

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

/-! ## Origins -/

section

variable {es : List (Entry Fact Action)}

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

/-- A stored fact is not at a step's event. -/
theorem ne_ev {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {u : Nat} {f : LFact Fact} (hu : es[u]? = some (Entry.st f)) :
    u ≠ pre.length + r.nFresh := by
  intro h; rw [h, hstep.event] at hu; cases hu

/-- An `Inc` step's counter: the stored fact it consumes. -/
theorem inc_prem {pre : List (Entry Fact Action)} {σ : Inc.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Inc σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.Counter σ.s σ.x))) ∧
      (Inc.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Inc] using this
  match hs, hln with
  | [u, u1], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Inc]))
    simp only [Inc, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Inc, Prem.isLinear], hlt⟩

/-- **Every stored counter comes from the `Create` step of its fresh value**, earlier. -/
theorem counter_root (hes : ReachableE rules es) : ∀ t : Nat, ∀ {s v : Bytes},
    es[t]? = some (.st (.user (Fact.Counter s v))) →
    ∃ (q : List (Entry Fact Action)) (σq : Create.Vars) (hsq : List Nat), StepAt rules es q Create σq hsq ∧
      s = freshValue q.length 32 ∧ q.length + 1 < t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro s v ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  rcases mem_rules hstep.mem with rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      refine ⟨pre, σ, hs, hstep, ?_, by simp only [Create]; omega⟩
      (rw [← hf.1]; try dsimp only [Create.s]; rw [freshVec_get pre.length 1 0 (by decide)])
      simp
  · simp only [Inc, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      obtain ⟨u, hu, -, hult⟩ := inc_prem hstep
      obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := ih u (by simp only [Inc]; omega) hu
      exact ⟨q, σq, hsq, hq, hf.1 ▸ hqs, by simp only [Inc]; omega⟩

/-- Every stored counter is a union of ones. -/
theorem counter_val (hes : ReachableE rules es) : ∀ t : Nat, ∀ {s v : Bytes},
    es[t]? = some (.st (.user (Fact.Counter s v))) → ∃ n, v = U (n + 1) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro s v ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  rcases mem_rules hstep.mem with rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      exact ⟨0, by rw [← hf.2, U_one]⟩
  · simp only [Inc, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      obtain ⟨u, hu, -, hult⟩ := inc_prem hstep
      obtain ⟨n, hn⟩ := ih u (by simp only [Inc]; omega) hu
      exact ⟨n + 1, by rw [← hf.2, app_union, hn, ← U_one, U_add, Nat.add_comm]⟩

/-- **One chain per counter**: no stored `Counter(s, _)` lies between a fact of `s` and the `Inc`
    step that consumes it. -/
theorem no_overlap (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {s v : Bytes},
    es[t]? = some (.st (.user (Fact.Counter s v))) →
    ∀ {p : List (Entry Fact Action)} {σ : Inc.Vars} {hs : List Nat} {u : Nat},
      StepAt rules es p Inc σ hs → (Inc.instAt σ hs p.length).linear[0]? = some u →
      σ.s = s → u < t → t < p.length → False := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro s v ht p σ hs u hst hlu hss hut htp
  obtain ⟨u', hu', hlu', -⟩ := inc_prem hst
  obtain rfl : u' = u := by rw [hlu] at hlu'; exact (Option.some.inj hlu').symm
  have h0 : Inc.nFresh = 0 := rfl
  obtain ⟨pre, r, σ', hs', c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  rcases mem_rules hstep.mem with rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := counter_root hes u' hu'
      have e : freshValue q.length 32 = freshValue (pre.length + 0) 32 := by
        (rw [← hqs, hss, ← hf.1]; try dsimp only [Create.s]; rw [freshVec_get pre.length 1 0 (by decide)])
      have := (freshValue_inj₂ e).1
      simp only [Create] at hut
      omega
  · simp only [Inc, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      obtain ⟨w, hw, hlw, hwlt⟩ := inc_prem hstep
      have hne := ne_ev hstep hu'
      rcases Nat.lt_trichotomy w u' with hwu | rfl | huw
      · exact ih u' (by omega) hu' hstep hlw (hf.1.trans hss.symm) hwu (by omega)
      · have := (hl _ _ 0 0 _ _ _ hst.event hstep.event hlu hlw).1
        simp only [Inc] at this
        omega
      · exact ih w (by omega) hw hst hlu (hss.trans hf.1.symm) huw (by omega)

/-- **Counters grow**: an `Inc` step of `s` before a stored `Counter(s, U (n + 1))` held fewer ones. -/
theorem grows (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {s : Bytes} {n : Nat},
    es[t]? = some (.st (.user (Fact.Counter s (U (n + 1))))) →
    ∀ {p : List (Entry Fact Action)} {σ : Inc.Vars} {hs : List Nat} {m : Nat},
      StepAt rules es p Inc σ hs → σ.s = s → σ.x = U (m + 1) → p.length < t → m < n := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro s n ht p σ hs m hst hss hsx hpt
  obtain ⟨u, hu, hlu, hult⟩ := inc_prem hst
  have h0 : Inc.nFresh = 0 := rfl
  obtain ⟨pre, r, σ', hs', c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  rcases mem_rules hstep.mem with rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := counter_root hes u hu
      have e : freshValue q.length 32 = freshValue (pre.length + 0) 32 := by
        (rw [← hqs, hss, ← hf.1]; try dsimp only [Create.s]; rw [freshVec_get pre.length 1 0 (by decide)])
      have := (freshValue_inj₂ e).1
      simp only [Create] at hpt
      exfalso
      omega
  · simp only [Inc, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Counter.injEq] at hf
      obtain ⟨w, hw, hlw, hwlt⟩ := inc_prem hstep
      obtain ⟨k, hk⟩ := counter_val hes w hw
      have hn : n = k + 1 := by
        have := hf.2
        rw [hk, app_union, ← U_one, U_add] at this
        have := U_inj this
        omega
      have hs's : σ'.s = s := hf.1
      simp only [Inc] at hpt
      rcases Nat.lt_or_ge p.length pre.length with hlt | hge
      · rcases Nat.lt_trichotomy u w with huw | rfl | hwu
        · rcases Nat.lt_or_ge p.length w with hpw | hwp
          · have := ih w (by omega) (s := s) (n := k) (by rw [← hk, ← hs's]; exact hw) hst hss hsx hpw
            omega
          · exfalso
            have hne := ne_ev hst hw
            exact no_overlap hes hl w hw hst hlu (hss.trans hs's.symm) huw (by omega)
        · exfalso
          have := (hl _ _ 0 0 _ _ _ hst.event hstep.event hlu hlw).1
          simp only [Inc] at this
          omega
        · exfalso
          exact no_overlap hes hl u hu hstep hlw (hs's.trans hss.symm) hwu (by omega)
      · have hp : p.length = pre.length := by omega
        have e := hst.conc_eq hstep hp 0 (by simp [Inc]) (by simp [Inc])
        simp only [Inc, List.getElem_cons_zero, Fact.Counter.injEq] at e
        have e2 := e.2
        rw [hsx, hk, app_union, app_union, ← U_one, U_add, U_add] at e2
        have := U_inj e2
        omega

/-- **The core of `counter_increases`.** -/
theorem increases (hes : ReachableE rules es) (hl : LinearE es) {s x y : Bytes} {i j : Nat}
    (hi : ActionAt (build es) i (LAction.user (Action.Counter s x)))
    (hj : ActionAt (build es) j (LAction.user (Action.Counter s y))) (hij : i < j) :
    ∃ z, IsNormal sig z ∧ add(x, z) = y := by
  obtain ⟨pi, ri, σi, hsi, hsti, rfl, hmi⟩ := step_of hes hi
  rcases mem_rules hsti.mem with rfl | rfl
  · simp [Create] at hmi
  simp only [Inc, List.mem_singleton, Action.Counter.injEq] at hmi
  obtain ⟨pj, rj, σj, hsj, hstj, rfl, hmj⟩ := step_of hes hj
  rcases mem_rules hstj.mem with rfl | rfl
  · simp [Create] at hmj
  simp only [Inc, List.mem_singleton, Action.Counter.injEq] at hmj
  have h0 : Inc.nFresh = 0 := rfl
  obtain ⟨ui, hui, hlui, huilt⟩ := inc_prem hsti
  obtain ⟨uj, huj, hluj, hujlt⟩ := inc_prem hstj
  obtain ⟨m, hm⟩ := counter_val hes ui hui
  obtain ⟨n, hn⟩ := counter_val hes uj huj
  have hss : σi.s = σj.s := hmi.1.symm.trans hmj.1
  have hmn : m < n := by
    rcases Nat.lt_or_ge pi.length uj with hlt | hge
    · exact grows hes hl uj (by rw [← hn]; exact huj) hsti hss hm hlt
    · exfalso
      have hne := ne_ev hsti huj
      rcases Nat.lt_trichotomy ui uj with h1 | rfl | h2
      · exact no_overlap hes hl uj huj hsti hlui hss h1 (by omega)
      · have := (hl _ _ 0 0 _ _ _ hsti.event hstj.event hlui hluj).1
        simp only [Inc] at this
        omega
      · exact no_overlap hes hl ui hui hstj hluj hss.symm h2 (by omega)
  obtain ⟨d, hd⟩ : ∃ d, n - m = d + 1 := ⟨n - m - 1, by omega⟩
  refine ⟨U (d + 1), U_normal d, ?_⟩
  rw [hmi.2, hmj.2, hm, hn, app_union, U_add]
  congr 1
  omega

end

/-! ## The lemmas -/

theorem counter_start_proof : counter_start := by
  rintro tr h - - i x s hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
  rcases mem_rules hst.mem with rfl | rfl
  · simp [Create] at hm
  simp only [Inc, List.mem_singleton, Action.Counter.injEq] at hm
  obtain ⟨u, hu, -, hult⟩ := inc_prem hst
  obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := counter_root hes u hu
  refine ⟨q.length + Create.nFresh, ?_, by simp only [Create, Inc]; omega⟩
  rw [hm.1, hqs]
  refine act_of_step hq ?_
  simp only [Create, List.mem_singleton, Action.Start.injEq]
  (try dsimp only [Create.s]; rw [freshVec_get q.length 1 0 (by decide)])
  simp

theorem counter_increases_proof : counter_increases := by
  rintro tr h hlin - x - y i j s ⟨hi, hj⟩ hij
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  exact increases hes ((linear_build trace_disjoint es).1 hlin) hi hj hij

theorem counters_linear_order_proof : counters_linear_order := by
  rintro tr h hlin - x - y - i j s ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact .inl (.inl (increases hes hl hi hj hij))
  · obtain ⟨pi, ri, σi, hsi, hsti, rfl, hmi⟩ := step_of hes hi
    have hmj := act_in_inst hsti hj
    rcases mem_rules hsti.mem with rfl | rfl
    · simp [Create] at hmi
    simp only [Inc, List.mem_singleton, Action.Counter.injEq] at hmi hmj
    exact .inr (hmj.2.trans hmi.2.symm)
  · exact .inl (.inr (increases hes hl hj hi hji))

end counter
