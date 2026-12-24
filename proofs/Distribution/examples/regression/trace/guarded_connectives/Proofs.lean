/-
  Design document §16 (D70): `restriction_applies`: `A(x, y)` has `x = y` (`Start` logs `A(~x, ~x)`), so the restriction's disjunction collapses of `examples/regression/trace/guarded-connectives.spthy`, without hypotheses.

  Also the negations of the exists-trace lemmas that Tamarin falsifies:
  `collapsed_disjunction_wrong_action` (`C` only carries `'public'`, `A`'s arguments are the fresh
  value of `Start`) and `collapsed_disjunction_wrong_order` (the `Pending(x)` that `Finish` reads is
  stored by the `Start` step that logs `A(x, x)`, since fresh values are unique, so `B(x)` comes
  after `A(x, x)`).
-/
import Distribution.examples.regression.trace.guarded_connectives.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace GuardedConnectives

#tamarin_disjointness

theorem restriction_applies_proof : restriction_applies := by
  intro tr h _ hres x y i hi
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl
  · simp only [Start, List.mem_cons, List.not_mem_nil, or_false, Action.A.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    rcases hres.1 _ _ i hi with h1 | h1 <;> exact h1
  · simp [Finish] at ha

theorem fresh_ne_pub {n : Nat} {s : String} (h : freshValue n 32 = pub s) : False := by
  have := isFresh_freshValue n
  rw [h] at this
  simp [isFresh, pub, bytes_disjoint.rnd_lit] at this

/-- `A(x, y)` is logged by `Start`, with `x = y` its fresh value. -/
theorem a_args {tr : ExecTrace} (h : tr.Reachable transition) {x y : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.A x y))) : y = x ∧ ∃ n, x = freshValue n 32 := by
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl
  · simp only [Start, List.mem_cons, List.not_mem_nil, or_false, Action.A.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨rfl, b + 0, by (try dsimp only [Start.x]); rw [freshVec_get _ _ 0 (by decide)]⟩
  · simp [Finish] at ha

/-- `C(z)` has `z = 'public'`. -/
theorem c_public {tr : ExecTrace} (h : tr.Reachable transition) {z : Bytes} {j : Nat}
    (hj : ActionAt tr j (LAction.user (Action.C z))) : z = pub "public" := by
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hj
  rcases mem_rules hr with rfl | rfl
  · simp [Start] at ha
  · simpa [Finish] using ha

theorem collapsed_disjunction_wrong_action_proof : ¬ collapsed_disjunction_wrong_action := by
  rintro ⟨_, h, -, -, x, y, i, hi, ⟨j, hj, -⟩ | ⟨j, hj, -⟩⟩ <;>
    obtain ⟨hy, n, hx⟩ := a_args h hi
  · exact fresh_ne_pub (hx.symm.trans (c_public h hj))
  · exact fresh_ne_pub (hx.symm.trans (hy.symm.trans (c_public h hj)))

/-- A stored `Pending(x)`: the conclusion of the `Start` step whose fresh value is `x`. -/
theorem pending_origin {es : List (Entry Fact Action)} (hes : ReachableE rules es) {h : Nat} {x : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.Pending x)))) :
    ∃ pre σ hs, StepAt rules es pre Start σ hs ∧ x = freshValue (pre.length + 0) 32 ∧
      h = pre.length + Start.nFresh + 1 + 0 := by
  obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep0.mem with rfl | rfl
  · simp only [Start, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Pending.injEq] at hf
      exact ⟨pre0, σ0, hs0, hstep0, by (rw [← hf]; try dsimp only [Start.x]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp [Finish] at hc

/-- **`B(x)` comes after `A(x, x)`.** -/
theorem b_after {tr : ExecTrace} (hr : tr.Reachable transition) {x y : Bytes} {i j : Nat}
    (hi : ActionAt tr i (LAction.user (Action.A x y))) (hj : ActionAt tr j (LAction.user (Action.B x))) :
    i < j := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨preA, rA, σA, hsA, hstepA, hposA, rfl, hactA⟩ := user_action_origin hes hri hmem
  obtain ⟨rj, hrj, hmemj⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨preB, rB, σB, hsB, hstepB, hposB, rfl, hactB⟩ := user_action_origin hes hrj hmemj
  rcases mem_rules hstepA.mem with rfl | rfl
  · rcases mem_rules hstepB.mem with rfl | rfl
    · simp [Start] at hactB
    · simp only [Start, List.mem_cons, List.not_mem_nil, or_false, Action.A.injEq] at hactA
      simp only [Finish, List.mem_cons, List.not_mem_nil, or_false, Action.B.injEq] at hactB
      have hl1 : hsB.length = 1 := by have := hstepB.checks.1; simpa [Finish] using this
      match hsB, hl1 with
      | [h0], _ =>
        obtain ⟨hlt, hst⟩ := hstepB.prem (Prem.linear (.user (Fact.Pending σB.x)), h0) (by simp [Finish])
        obtain ⟨preS, σS, hsS, hstepS, hxS, rfl⟩ := pending_origin hes hst
        have hxA : x = freshValue (preA.length + 0) 32 := by
          rw [hactA.1]; (try dsimp only [Start.x]); rw [freshVec_get _ _ 0 (by decide)]
        rcases hactB with hB | hB
        · have hp := (hstepA.fresh_unique rule_names_nodup hstepS (by decide) (by decide)
            (hxA.symm.trans (hB.trans hxS))).1
          have e1 : Start.nFresh = 1 := rfl
          have e0 : Finish.nFresh = 0 := rfl
          omega
        · simp at hB
  · simp [Finish] at hactA

theorem collapsed_disjunction_wrong_order_proof : ¬ collapsed_disjunction_wrong_order := by
  rintro ⟨_, h, -, -, x, y, i, hi, ⟨j, hj, hji⟩ | ⟨j, hj, hji⟩⟩
  · exact absurd (b_after h hi hj) (by omega)
  · obtain ⟨rfl, -⟩ := a_args h hi
    exact absurd (b_after h hi hj) (by omega)

end GuardedConnectives
