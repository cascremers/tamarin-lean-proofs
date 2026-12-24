/-
  Design document §16 (D70): the five lemmas of `examples/regression/trace/msr-injective-last.spthy`
  that Tamarin verifies, without hypotheses.

  `Create` produces `S(id)` and `Once(id)` for its fresh `id`; `Use` consumes both and produces
  `S(id)`; `Fin` consumes `S(id)`. So there is at most one `Fin(id)` (`fin_unique`): a `Use` consumes
  the single `Once(id)`, so there is at most one `Use` for `id` (`use_unique`); the `S(id)` it
  consumes is `Create`'s (not its own output, which comes after it), so a `Fin` consumes `Create`'s
  `S(id)` only if no `Use` exists, and otherwise the `Use`'s (the origin lemmas, `Linear`).
-/
import Distribution.examples.regression.trace.msr_injective_last.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace InjectiveLast

#tamarin_disjointness

/-- A stored `S(id)`: from the `Create` instance of `id`, or from a `Use` step for `id`. -/
theorem s_origin {es : List (Entry Fact Action)} (hes : ReachableE rules es) {h : Nat} {id : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.S id)))) :
    (∃ pre σ hs, StepAt rules es pre Create σ hs ∧ id = freshValue (pre.length + 0) 32 ∧
      h = pre.length + Create.nFresh + 1 + 0) ∨
    (∃ pre σ hs, StepAt rules es pre Use σ hs ∧ σ.id = id ∧ h = pre.length + Use.nFresh + 1 + 0) := by
  obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep0.mem with rfl | rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.S.injEq] at hf
      exact .inl ⟨pre0, σ0, hs0, hstep0, by (rw [← hf]; try dsimp only [Create.id]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
    | 1, _ => simp at hf
  · simp only [Use, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.S.injEq] at hf
      exact .inr ⟨pre0, σ0, hs0, hstep0, hf, rfl⟩
  · simp [Fin] at hc

/-- A stored `Once(id)`: from the `Create` instance of `id`. -/
theorem once_origin {es : List (Entry Fact Action)} (hes : ReachableE rules es) {h : Nat} {id : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.Once id)))) :
    ∃ pre σ hs, StepAt rules es pre Create σ hs ∧ id = freshValue (pre.length + 0) 32 ∧
      h = pre.length + Create.nFresh + 1 + 1 := by
  obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep0.mem with rfl | rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Once.injEq] at hf
      exact ⟨pre0, σ0, hs0, hstep0, by (rw [← hf]; try dsimp only [Create.id]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp only [Use, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
  · simp [Fin] at hc

/-- The premises of a `Use` step: `S(id)` at `a` and `Once(id)` at `b`. -/
theorem use_prems {es pre : List (Entry Fact Action)} {σ : Use.Vars} {hs : List Nat}
    (hu : StepAt rules es pre Use σ hs) :
    ∃ a b, hs = [a, b] ∧ a < pre.length ∧ es[a]? = some (.st (.user (Fact.S σ.id))) ∧
      es[b]? = some (.st (.user (Fact.Once σ.id))) := by
  have hl2 : hs.length = 2 := by have := hu.checks.1; simpa [Use] using this
  match hs, hl2 with
  | [a, b], _ =>
    obtain ⟨ha, hsa⟩ := hu.prem (Prem.linear (.user (Fact.S σ.id)), a) (by simp [Use])
    obtain ⟨-, hsb⟩ := hu.prem (Prem.linear (.user (Fact.Once σ.id)), b) (by simp [Use])
    exact ⟨a, b, rfl, ha, hsa, hsb⟩

/-- **At most one `Use` step for `id`**: both would consume the single `Once(id)`. -/
theorem use_unique {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    {p p' : List (Entry Fact Action)} {σ σ' : Use.Vars} {hs hs' : List Nat}
    (hu : StepAt rules es p Use σ hs) (hu' : StepAt rules es p' Use σ' hs') (he : σ.id = σ'.id) :
    p.length = p'.length := by
  obtain ⟨a, b, rfl, -, -, hb⟩ := use_prems hu
  obtain ⟨a', b', rfl, -, -, hb'⟩ := use_prems hu'
  obtain ⟨c1, _, _, hc1, hx1, rfl⟩ := once_origin hes hb
  obtain ⟨c2, _, _, hc2, hx2, rfl⟩ := once_origin hes hb'
  rw [he] at hx1
  obtain ⟨hp, -, -⟩ := hc1.fresh_unique rule_names_nodup hc2 (by decide) (by decide) (hx1.symm.trans hx2)
  have ev := hu.event
  rw [hp] at ev
  have := (hl _ _ 1 1 (c2.length + Create.nFresh + 1 + 1) _ _ ev hu'.event
    (by simp [Rule.instAt, mkInstance, Use, Prem.isLinear]) (by simp [Rule.instAt, mkInstance, Use, Prem.isLinear])).1
  have h0 : Use.nFresh = 0 := rfl
  omega

/-- **A `Use` step consumes the `S(id)` of the `Create` instance of `id`**: a `Use`'s `S(id)` would be
    its own output, which comes after it. -/
theorem use_consumes_create {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    {p : List (Entry Fact Action)} {σ : Use.Vars} {hs : List Nat} (hu : StepAt rules es p Use σ hs) :
    ∃ a b c σc hsc, hs = [a, b] ∧ StepAt rules es c Create σc hsc ∧ σ.id = freshValue (c.length + 0) 32 ∧
      a = c.length + Create.nFresh + 1 + 0 := by
  obtain ⟨a, b, rfl, ha, hsa, -⟩ := use_prems hu
  rcases s_origin hes hsa with ⟨c, σc, hsc, hc, hx, rfl⟩ | ⟨p'', σ'', hs'', hu'', he, rfl⟩
  · exact ⟨_, b, c, σc, hsc, rfl, hc, hx, rfl⟩
  · have := use_unique hes hl hu'' hu he
    have h0 : Use.nFresh = 0 := rfl
    omega

/-- The event of a `Fin` step for `id`, and the `S(id)` it consumes. -/
theorem fin_s {es : List (Entry Fact Action)} (hes : ReachableE rules es) {id : Bytes} {j : Nat}
    (hj : ActionAt (build es) j (LAction.user (Action.Fin id))) :
    ∃ (ri : RuleInstance Action) (h : Nat), es[j]? = some (.ev ri) ∧ ri.linear[0]? = some h ∧ ri.rule = "Fin" ∧
      es[h]? = some (.st (.user (Fact.S id))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp [Create] at hact
  · simp [Use] at hact
  · simp only [Fin, List.mem_cons, List.not_mem_nil, or_false, Action.Fin.injEq, reduceCtorEq] at hact
    have hl1 : hs.length = 1 := by have := hstep.checks.1; simpa [Fin] using this
    match hs, hl1 with
    | [h], _ =>
      obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.S σ.id)), h) (by simp [Fin])
      refine ⟨_, h, hri, by simp [Rule.instAt, mkInstance, Fin, Prem.isLinear], by simp [Rule.instAt, mkInstance, Fin], ?_⟩
      rw [hact]; exact hst

/-- A `Fin` step does not consume the `S(id)` that a `Use` step consumes. -/
theorem fin_ne_use {es : List (Entry Fact Action)} (hl : LinearE es) {j h : Nat} {ri : RuleInstance Action}
    (hri : es[j]? = some (.ev ri)) (hlin : ri.linear[0]? = some h) (hname : ri.rule = "Fin")
    {p : List (Entry Fact Action)} {σ : Use.Vars} {b : Nat} (hu : StepAt rules es p Use σ [h, b]) : False := by
  have hj := (hl _ _ 0 0 h _ _ hri hu.event hlin (by simp [Rule.instAt, mkInstance, Use, Prem.isLinear])).1
  rw [hj, hu.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  rw [← hri] at hname
  simp [Rule.instAt, mkInstance, Use] at hname

/-- **At most one `Fin(id)`.** -/
theorem fin_unique {tr : ExecTrace} (hr : tr.Reachable transition) (hlin : Linear Action tr) {id : Bytes} {j k : Nat}
    (hj : ActionAt tr j (LAction.user (Action.Fin id))) (hk : ActionAt tr k (LAction.user (Action.Fin id))) :
    j = k := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, h, hri, hlin0, hname, hs⟩ := fin_s hes hj
  obtain ⟨ri', h', hri', hlin0', hname', hs'⟩ := fin_s hes hk
  suffices heq : h = h' by
    subst heq
    exact (hl _ _ 0 0 _ _ _ hri hri' hlin0 hlin0').1
  rcases s_origin hes hs with ⟨c, σc, hsc, hc, hx, rfl⟩ | ⟨p, σ, hsu, hu, he, rfl⟩ <;>
    rcases s_origin hes hs' with ⟨c', σc', hsc', hc', hx', rfl⟩ | ⟨p', σ', hsu', hu', he', rfl⟩
  · obtain ⟨hp, -, -⟩ := hc.fresh_unique rule_names_nodup hc' (by decide) (by decide) (hx.symm.trans hx')
    rw [hp]
  · -- `k`'s `S(id)` is a `Use`'s, which consumed `Create`'s, the one `j` consumes
    obtain ⟨a, b, c'', σ'', hs'', rfl, hc'', hx'', rfl⟩ := use_consumes_create hes hl hu'
    rw [he'] at hx''
    obtain ⟨hp, -, -⟩ := hc.fresh_unique rule_names_nodup hc'' (by decide) (by decide) (hx.symm.trans hx'')
    rw [← hp] at hu'
    exact (fin_ne_use hl hri hlin0 hname hu').elim
  · obtain ⟨a, b, c'', σ'', hs'', rfl, hc'', hx'', rfl⟩ := use_consumes_create hes hl hu
    rw [he] at hx''
    obtain ⟨hp, -, -⟩ := hc'.fresh_unique rule_names_nodup hc'' (by decide) (by decide) (hx'.symm.trans hx'')
    rw [← hp] at hu
    exact (fin_ne_use hl hri' hlin0' hname' hu).elim
  · rw [use_unique hes hl hu hu' (he.trans he'.symm)]

theorem distinct_finals_impossible_proof : distinct_finals_impossible :=
  fun _ h hlin _ _ _ _ _ ⟨_, hj, hk, _⟩ => fin_unique h hlin hj hk

theorem ordered_finals_impossible_proof : ordered_finals_impossible := by
  rintro tr h hlin - id i j k ⟨-, hj, hk, -, hjk⟩
  have := fin_unique h hlin hj hk
  omega

theorem reverse_ordered_finals_impossible_proof : reverse_ordered_finals_impossible := by
  rintro tr h hlin - id i j k ⟨-, hj, hk, -, hkj⟩
  have := fin_unique h hlin hj hk
  omega

theorem transitively_ordered_finals_impossible_proof : transitively_ordered_finals_impossible := by
  rintro tr h hlin - id i j u k ⟨-, hj, -, hk, -, hju, huk⟩
  have := fin_unique h hlin hj hk
  omega

/-- `FinArgument(id, x)` is logged with `Fin(id)`, in the same instance. -/
theorem fin_of_arg {tr : ExecTrace} (hr : tr.Reachable transition) {id x : Bytes} {j : Nat}
    (hj : ActionAt tr j (LAction.user (Action.FinArgument id x))) : ActionAt tr j (LAction.user (Action.Fin id)) := by
  obtain ⟨r, σ, b, hr', -, ha, hall⟩ := action_siblings trace_disjoint hr hj
  rcases mem_rules hr' with rfl | rfl | rfl
  · simp [Create] at ha
  · simp [Use] at ha
  · simp only [Fin, List.mem_cons, List.not_mem_nil, or_false, Action.FinArgument.injEq, reduceCtorEq,
      false_or] at ha
    obtain ⟨rfl, -⟩ := ha
    exact hall _ (by simp [Fin])

/-- Two `FinArgument(id, ·)` at one position come from one `Fin` instance: the same argument. -/
theorem fin_arg_eq {tr : ExecTrace} (hr : tr.Reachable transition) {id x y : Bytes} {j : Nat}
    (hx : ActionAt tr j (LAction.user (Action.FinArgument id x)))
    (hy : ActionAt tr j (LAction.user (Action.FinArgument id y))) : x = y := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hx
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build trace_disjoint es j _).1 hy
  rw [hri] at hri'
  simp only [Option.some.injEq, Entry.ev.injEq] at hri'
  subst hri'
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp [Create] at hact
  · simp [Use] at hact
  · simp [Rule.instAt, mkInstance, Fin] at hmem hmem'
    rw [hmem.2, hmem'.2]

theorem incompatible_final_arguments_proof : incompatible_final_arguments := by
  rintro tr h hlin - id i j k ⟨-, hj, hk, -, -⟩
  have hjk := fin_unique h hlin (fin_of_arg h hj) (fin_of_arg h hk)
  subst hjk
  exact absurd (pub_eq_pub.1 (fin_arg_eq h hj hk)) (by decide)

end InjectiveLast
