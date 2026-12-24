/-
  `Use_charn` and `Destroy_charn` of
  `examples/loops/Minimal_Create_Use_Destroy.spthy`, without hypotheses.

  `Create` stores a token `Object(x)` for its fresh `x`; `Use` consumes it and stores it again;
  `Destroy` consumes it. As in `Distribution/examples/loops/Minimal_Loop_Example/Proofs.lean`: `Create(x)` comes before every token
  (induction on its position), and the tokens form one chain (`chain_order`, with `Linear`), so
  `Destroy` consumes the last token, after every `Use`, and is unique.
-/
import Distribution.examples.loops.Minimal_Create_Use_Destroy.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace Minimal_Create_Use_Destroy

#tamarin_disjointness

section Chain

variable {es : List (Entry Fact Action)}

/-- The token `A(x)` stored at `t`. -/
def tokA (es : List (Entry Fact Action)) (x : Bytes) (t : Nat) : Prop := es[t]? = some (.st (.user (Fact.Object x)))

/-- The step at `e` consumes the token at `t`. -/
def cons (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  ∃ ri : RuleInstance Action, es[e]? = some (.ev ri) ∧ ri.linear[0]? = some t

/-- The `Use` step at `e` consumes the token `A(x)` at `t` (and stores one at `e + 1`). -/
def loopAt (es : List (Entry Fact Action)) (x : Bytes) (e t : Nat) : Prop :=
  cons es e t ∧ t < e ∧ tokA es x t ∧ ∃ ri : RuleInstance Action, es[e]? = some (.ev ri) ∧ ri.rule = "Use"

/-- A stored `A(x)`: from `Create` (with `x` its fresh value) or a `Use` step. -/
theorem a_origin (hes : ReachableE rules es) {t : Nat} {x : Bytes} (ht : tokA es x t) :
    (∃ pre σ hs, StepAt rules es pre Create σ hs ∧ x = freshValue (pre.length + 0) 32 ∧
      t = pre.length + Create.nFresh + 1 + 0) ∨
    (∃ pre σ hs, StepAt rules es pre Use σ hs ∧ σ.x = x ∧ t = pre.length + Use.nFresh + 1 + 0) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Object.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf]; try dsimp only [Create.x]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp only [Use, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Object.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf, rfl⟩
  · simp [Destroy] at hc

/-- A `Use` step consumes a token of its `x`, stored before it. -/
theorem loop_step (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : Use.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Use σ hs) :
    ∃ t, hs = [t] ∧ t < pre.length ∧ tokA es σ.x t := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Use] using this
  match hs, hln with
  | [t], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Use]))
    simp only [Use, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf
    exact ⟨t, rfl, hlt, hf⟩

/-- An event logging `a`, from the step of rule `r` (named `n`) that consumes a token of `x`. -/
theorem consumer (hes : ReachableE rules es) {j : Nat} {x : Bytes} {a : Action} {n : String}
    (hj : ActionAt (build es) j (LAction.user a))
    (ha : (a = Action.Use x ∧ n = "Use") ∨ (a = Action.Destroy x ∧ n = "Destroy")) :
    ∃ (ri : RuleInstance Action) (t : Nat), es[j]? = some (.ev ri) ∧ ri.linear[0]? = some t ∧ t < j ∧ tokA es x t ∧
      ri.rule = n := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases mem_rules hstep.mem with rfl | rfl | rfl
    · simp [Create] at hact
    · simp only [Use, List.mem_singleton, Action.Use.injEq] at hact
      obtain ⟨t, rfl, hlt, ht⟩ := loop_step hes hstep
      refine ⟨_, t, hri, by simp [Rule.instAt, mkInstance, Use, Prem.isLinear], by simp [Use]; omega, ?_,
        by simp [Rule.instAt, mkInstance, Use]⟩
      rw [hact]; exact ht
    · simp [Destroy] at hact
  · rcases mem_rules hstep.mem with rfl | rfl | rfl
    · simp [Create] at hact
    · simp [Use] at hact
    · simp only [Destroy, List.mem_singleton, Action.Destroy.injEq] at hact
      have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Destroy] using this
      match hs, hln with
      | [t], _ =>
        obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Destroy]))
        simp only [Destroy, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf
        refine ⟨_, t, hri, by simp [Rule.instAt, mkInstance, Destroy, Prem.isLinear], by simp [Destroy]; omega, ?_,
          by simp [Rule.instAt, mkInstance, Destroy]⟩
        rw [hact]; exact hf

/-- **`Create(x)` comes before every token of `x`.** -/
theorem token_start (hes : ReachableE rules es) {x : Bytes} :
    ∀ t, tokA es x t → ∃ pre σ hs, StepAt rules es pre Create σ hs ∧ x = freshValue (pre.length + 0) 32 ∧
      pre.length + Create.nFresh + 1 + 0 ≤ t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => tokA es x t → ∃ pre σ hs, StepAt rules es pre Create σ hs ∧
    x = freshValue (pre.length + 0) 32 ∧ pre.length + Create.nFresh + 1 + 0 ≤ t) t ?_
  intro t ih ht
  rcases a_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hx, rfl⟩
  · exact ⟨pre, σ, hs, hstep, hx, Nat.le_refl _⟩
  · obtain ⟨t', rfl, hlt, ht'⟩ := loop_step hes hstep
    rw [hx] at ht'
    obtain ⟨p, σ', hs', hst, hx', hle⟩ := ih t' (by simp [Use]; omega) ht'
    exact ⟨p, σ', hs', hst, hx', by simp [Use]; omega⟩

/-- **The tokens of `x` form one chain.** -/
theorem chain (hes : ReachableE rules es) (hl : LinearE es) {x : Bytes} :
    ∀ t2 t1, tokA es x t1 → tokA es x t2 → t1 < t2 → ∃ e, loopAt es x e t1 ∧ e < t2 := by
  intro t2 t1 h1 h2 hlt
  obtain ⟨p, σ0, hs0, hst0, hx0, -⟩ := token_start hes t1 h1
  refine chain_order (tok := tokA es x) (cons := cons es) (loop := loopAt es x)
    (t0 := p.length + Create.nFresh + 1 + 0) (fun e t h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ ?_ ?_ t2 t1 h1 h2 hlt
  · intro t ht
    rcases a_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hx, rfl⟩
    · obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hstep (by decide) (by decide) (hx0.symm.trans hx)
      exact .inl (by rw [hp])
    · obtain ⟨t', rfl, hlt', ht'⟩ := loop_step hes hstep
      rw [hx] at ht'
      refine .inr ⟨pre.length + Use.nFresh, t', ⟨⟨_, hstep.event, by simp [Rule.instAt, mkInstance, Use,
        Prem.isLinear]⟩, by simp [Use]; omega, ht', _, hstep.event, by simp [Rule.instAt, mkInstance, Use]⟩, rfl⟩
  · intro t ht
    obtain ⟨q, σ', hs', hst', hx', hle⟩ := token_start hes t ht
    obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hx0.symm.trans hx')
    omega
  · rintro e e' t ⟨ri, hri, hli⟩ ⟨ri', hri', hli'⟩
    exact (hl e e' 0 0 t ri ri' hri hri' hli hli').1

end Chain

theorem start_of_consumer {tr : ExecTrace} (h : tr.Reachable transition) {x : Bytes} {j : Nat} {a : Action}
    {n : String} (hj : ActionAt tr j (LAction.user a))
    (ha : (a = Action.Use x ∧ n = "Use") ∨ (a = Action.Destroy x ∧ n = "Destroy")) :
    ∃ i, ActionAt tr i (LAction.user (Action.Create x)) ∧ i < j := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, t, hri, hli, hlt, ht, -⟩ := consumer hes hj ha
  obtain ⟨p, σ, hs, hst, hx, hle⟩ := token_start hes t ht
  refine ⟨p.length + Create.nFresh, (actionAt_build trace_disjoint es _ _).2 ⟨_, hst.event, ?_⟩, by omega⟩
  simp only [Rule.instAt, mkInstance, Create, List.map_cons, List.map_nil, List.mem_singleton, LAction.user.injEq,
    Action.Create.injEq]
  (rw [hx]; try dsimp only [Create.x]; rw [freshVec_get _ _ 0 (by decide)])

theorem Use_charn_proof : Use_charn :=
  fun _ h _ _ _ _ hj => start_of_consumer h hj (.inl ⟨rfl, rfl⟩)

theorem create_before_destroy {tr : ExecTrace} (h : tr.Reachable transition) {x : Bytes} {j : Nat}
    (hj : ActionAt tr j (LAction.user (Action.Destroy x))) : ∃ i, ActionAt tr i (LAction.user (Action.Create x)) ∧ i < j :=
  start_of_consumer h hj (.inr ⟨rfl, rfl⟩)

/-- Two steps with different rule names are not at the same position. -/
theorem names_ne {es : List (Entry Fact Action)} {e : Nat} {ri ri' : RuleInstance Action}
    (h : es[e]? = some (.ev ri)) (h' : es[e]? = some (.ev ri')) (hn : ri.rule ≠ ri'.rule) : False := by
  rw [h] at h'
  simp only [Option.some.injEq, Entry.ev.injEq] at h'
  exact hn (by rw [h'])

theorem use_before_destroy {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr) {x : Bytes}
    {i j : Nat} (hj : ActionAt tr j (LAction.user (Action.Destroy x))) (hi : ActionAt tr i (LAction.user (Action.Use x))) :
    i < j := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨rs, t1, hrs, hls, hlt1, ht1, hns⟩ := consumer hes hj (.inr ⟨rfl, rfl⟩)
  obtain ⟨rl, t2, hrl, hll, hlt2, ht2, hnl⟩ := consumer hes hi (.inl ⟨rfl, rfl⟩)
  rcases Nat.lt_trichotomy t1 t2 with hlt | rfl | hlt
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -, -, r2, hr2, hn2⟩, -⟩ := chain hes hl t2 t1 ht1 ht2 hlt
    obtain rfl := (hl e j 0 0 t1 r1 rs hr1 hrs hl1 hls).1
    exact (names_ne hr2 hrs (by rw [hn2, hns]; decide)).elim
  · obtain rfl := (hl j i 0 0 t1 rs rl hrs hrl hls hll).1
    exact (names_ne hrs hrl (by rw [hns, hnl]; decide)).elim
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -, -, -⟩, hle⟩ := chain hes hl t1 t2 ht2 ht1 hlt
    obtain rfl := (hl e i 0 0 t2 r1 rl hr1 hrl hl1 hll).1
    omega

theorem destroy_unique {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr) {x : Bytes}
    {i j : Nat} (hj : ActionAt tr j (LAction.user (Action.Destroy x))) (hi : ActionAt tr i (LAction.user (Action.Destroy x))) :
    i = j := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨rj, t1, hrj, hlj, -, ht1, hnj⟩ := consumer hes hj (.inr ⟨rfl, rfl⟩)
  obtain ⟨ri, t2, hri, hli, -, ht2, hni⟩ := consumer hes hi (.inr ⟨rfl, rfl⟩)
  rcases Nat.lt_trichotomy t1 t2 with hlt | rfl | hlt
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -, -, r2, hr2, hn2⟩, -⟩ := chain hes hl t2 t1 ht1 ht2 hlt
    obtain rfl := (hl e j 0 0 t1 r1 rj hr1 hrj hl1 hlj).1
    exact (names_ne hr2 hrj (by rw [hn2, hnj]; decide)).elim
  · exact (hl i j 0 0 t1 ri rj hri hrj hli hlj).1
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -, -, r2, hr2, hn2⟩, -⟩ := chain hes hl t1 t2 ht2 ht1 hlt
    obtain rfl := (hl e i 0 0 t2 r1 ri hr1 hri hl1 hli).1
    exact (names_ne hr2 hri (by rw [hn2, hni]; decide)).elim

/-- **`Destroy_charn`**: `Create(x)` before, every `Use(x)` before, and no other `Destroy(x)`. -/
theorem Destroy_charn_proof : Destroy_charn := fun _ h hlin _ _ _ hj =>
  ⟨create_before_destroy h hj, fun _ hi => use_before_destroy h hlin hj hi,
    fun _ hi => destroy_unique h hlin hj hi⟩

end Minimal_Create_Use_Destroy
