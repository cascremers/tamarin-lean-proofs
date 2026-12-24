/-
  Design document §16 (D70): `injectivity_check` of `examples/features/injectivity/injectivity.spthy`,
  without hypotheses.

  `Init` stores `Inj(~i)` for a fresh `~i`; `Copy` consumes `Inj(i)` and stores it again; `Remove`
  consumes it. The facts `Inj(id)` form a single chain from the `Init` step of the fresh `id`: no
  stored `Inj(id)` lies between a fact and the step that consumes it (`no_overlap`, by induction on
  positions; facts are linear). So after the `Remove` step of `id` no `Copy` step of `id` happens:
  the fact that such a step consumes would come from a later `Copy` step (induction on positions).
-/
import Distribution.examples.features.injectivity.injectivity.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace injectivity

#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem ne_ev {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {u : Nat} {f : LFact Fact} (hu : es[u]? = some (Entry.st f)) :
    u ≠ pre.length + r.nFresh := by
  intro h; rw [h, hstep.event] at hu; cases hu

theorem copy_prem {pre : List (Entry Fact Action)} {σ : Copy.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Copy σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.Inj σ.i))) ∧
      (Copy.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Copy] using this
  match hs, hln with
  | [u], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Copy]))
    simp only [Copy, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Copy, Prem.isLinear], hlt⟩

theorem remove_prem {pre : List (Entry Fact Action)} {σ : Remove.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Remove σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.Inj σ.i))) ∧
      (Remove.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Remove] using this
  match hs, hln with
  | [u], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Remove]))
    simp only [Remove, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Remove, Prem.isLinear], hlt⟩

/-- A stored `Inj` fact: from `Init` (its fresh value) or from `Copy`. -/
theorem inj_origin (hes : ReachableE rules es) {t : Nat} {c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Inj c)))) :
    (∃ (pre : List (Entry Fact Action)) (σ : Init.Vars) (hs : List Nat),
      StepAt rules es pre Init σ hs ∧ c = freshValue pre.length ∧ t = pre.length + 2) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : Copy.Vars) (hs : List Nat),
      StepAt rules es pre Copy σ hs ∧ c = σ.i ∧ t = pre.length + 1) := by
  obtain ⟨pre, r, σ, hs, c', hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp only [Init, List.length_cons, List.length_nil] at hc hf
    match c', hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Inj.injEq] at hf
      refine .inl ⟨pre, σ, hs, hstep, ?_, by simp [Init]⟩
      (rw [← hf]; try dsimp only [Init.i]; rw [freshVec_get pre.length 1 0 (by decide)])
      simp
  · simp only [Copy, List.length_cons, List.length_nil] at hc hf
    match c', hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Inj.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.symm, by simp [Copy]⟩
  · simp [Remove] at hm

/-- Every stored `Inj(id)` comes from the `Init` step of the fresh `id`, earlier. -/
theorem inj_root (hes : ReachableE rules es) : ∀ t : Nat, ∀ {c : Bytes},
    es[t]? = some (.st (.user (Fact.Inj c))) →
    ∃ (q : List (Entry Fact Action)) (σq : Init.Vars) (hsq : List Nat),
      StepAt rules es q Init σq hsq ∧ c = freshValue q.length ∧ q.length + 2 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro c ht
  rcases inj_origin hes ht with ⟨q, σq, hsq, hq, hc, rfl⟩ | ⟨q, σq, hsq, hq, hc, rfl⟩
  · exact ⟨q, σq, hsq, hq, hc, Nat.le_refl _⟩
  · obtain ⟨u, hu, -, hult⟩ := copy_prem hq
    obtain ⟨q', σq', hsq', hq', hc', hle⟩ := ih u (by omega) hu
    exact ⟨q', σq', hsq', hq', hc.trans hc', by omega⟩

/-- **One chain per value**: no stored `Inj(id)` lies between a fact `Inj(id)` and the step that
    consumes it. -/
theorem no_overlap (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {c : Bytes},
    es[t]? = some (.st (.user (Fact.Inj c))) →
    ∀ {p : Nat} {ri : RuleInstance Action} {u : Nat}, es[p]? = some (.ev ri) → ri.linear[0]? = some u →
      es[u]? = some (.st (.user (Fact.Inj c))) → u < t → t < p → False := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro c ht p ri u hp hlu hu hut htp
  rcases inj_origin hes ht with ⟨q, σq, hsq, hq, hc, rfl⟩ | ⟨q, σq, hsq, hq, hc, rfl⟩
  · obtain ⟨q', σq', hsq', hq', hc', hle⟩ := inj_root hes u hu
    have := (freshValue_inj₂ (hc.symm.trans hc')).1
    omega
  · obtain ⟨w, hw, hlw, hwlt⟩ := copy_prem hq
    have h0 : Copy.nFresh = 0 := rfl
    rw [← hc] at hw
    have hne := ne_ev hq hu
    rcases Nat.lt_trichotomy w u with hwu | rfl | huw
    · exact ih u (by omega) hu hq.event hlw hw hwu (by omega)
    · have := (hl _ _ 0 0 _ _ _ hq.event hp hlw hlu).1
      omega
    · exact ih w (by omega) hw hp hlu hu huw (by omega)

theorem copy_ne_remove {pc pr : List (Entry Fact Action)} {σc : Copy.Vars} {σr : Remove.Vars}
    {hsc hsr : List Nat} (hc : StepAt rules es pc Copy σc hsc) (hr : StepAt rules es pr Remove σr hsr) :
    pc.length ≠ pr.length := by
  intro h
  have e1 := hc.event
  have e2 := hr.event
  have h0 : Copy.nFresh = Remove.nFresh := rfl
  rw [h0, h, e2] at e1
  simp [Rule.instAt, mkInstance, Copy, Remove] at e1

end

theorem injectivity_check_proof : injectivity_check := by
  rintro tr h hlin - ⟨id, i, j, k, -, hj, hk, -, hjk⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pj, rj, σj, hsj, hstj, rfl, hmj⟩ := step_of hes hj
  rcases mem_rules hstj.mem with rfl | rfl | rfl
  · simp [Init] at hmj
  · simp [Copy] at hmj
  simp only [Remove, List.mem_singleton, Action.Removed.injEq] at hmj
  obtain ⟨uj, huj, hluj, hujlt⟩ := remove_prem hstj
  rw [← hmj] at huj
  have h0 : Copy.nFresh = 0 := rfl
  have h0' : Remove.nFresh = 0 := rfl
  -- no `Copy` step of `id` after the `Remove` step (induction on its position)
  have key : ∀ n : Nat, ∀ {pk : List (Entry Fact Action)} {σk : Copy.Vars} {hsk : List Nat},
      pk.length = n → StepAt rules es pk Copy σk hsk → σk.i = id → pj.length < pk.length → False := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro pk σk hsk hn hstk hid hlt
    obtain ⟨uk, huk, hluk, huklt⟩ := copy_prem hstk
    rw [hid] at huk
    rcases Nat.lt_trichotomy uk uj with h1 | rfl | h2
    · exact no_overlap hes hl uj huj hstk.event hluk huk h1 (by omega)
    · have := (hl _ _ 0 0 _ _ _ hstj.event hstk.event hluj hluk).1
      omega
    · rcases Nat.lt_or_ge uk pj.length with h3 | h3
      · exact no_overlap hes hl uk huk hstj.event hluj huj h2 (by omega)
      · rcases inj_origin hes huk with ⟨q, σq, hsq, hq, hc, hpos⟩ | ⟨q, σq, hsq, hq, hc, hpos⟩
        · obtain ⟨q', σq', hsq', hq', hc', hle⟩ := inj_root hes uj huj
          have := (freshValue_inj₂ (hc.symm.trans hc')).1
          omega
        · have hne := copy_ne_remove hq hstj
          have hne2 := ne_ev hstj huk
          exact ih q.length (by omega) rfl hq hc.symm (by omega)
  obtain ⟨pk, rk, σk, hsk, hstk, rfl, hmk⟩ := step_of hes hk
  rcases mem_rules hstk.mem with rfl | rfl | rfl
  · simp [Init] at hmk
  · simp only [Copy, List.mem_singleton, Action.Copied.injEq] at hmk
    exact key _ rfl hstk hmk.symm (by simp only [Copy, Remove] at hjk; omega)
  · simp [Remove] at hmk

end injectivity
