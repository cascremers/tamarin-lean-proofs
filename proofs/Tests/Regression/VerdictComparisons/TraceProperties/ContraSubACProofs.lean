/-
  Formerly a conflicting verdict from the translation (`Tests/Regression/VerdictComparisons/TraceProperties/ContraSubAC.spthy`):
  the subterm relation `<<` on a user-defined AC symbol.

  Tamarin's subterm reasoning (Cremers, Jacomme and Lukert, CSF 2023; rule S_subterm-ac-recurse,
  `processACSubterm` in `Theory/Tools/SubtermStore.hs`) treats every AC symbol without equations
  at its root like the multiset union: a sub-multiset is a strict subterm, so
  `madd($x, $y) << madd($x, $y, $z)`. Tamarin verifies `sub_exists` and falsifies `no_sub`.

  Since D290 the DSL states `<<` in a theory with such symbols as `Tamarin.StrictSubtermAC`
  (`TamarinDyLean/Semantics/Term.lean`), which has their sub-sums; before, it was `Tamarin.StrictSubterm`
  (sub-multisets of the builtin `union` only), and Lean proved the opposite verdicts (second
  review, finding 1). Now Lean agrees with Tamarin: both proofs below use the trace that the
  replay reproduces from Tamarin's (the attacker sends the public names `$x`, `$y`, `$z`, then
  rule `R` logs `A(madd($x, $y), madd($x, $y, $z))`); the replay checks this trace as well
  (`replayed`), but cannot prove lemmas with `<<` itself (they have no data for `Tamarin.Semantics`).
-/
import Regression.VerdictComparisons.TraceProperties.ContraSubAC

open DY Tamarin

namespace ContraSubAC.Witness

/-! ## The trace (as the replay builds it) -/

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "$x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "$y" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "$z" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ x := (.pub "$x" : GTerm).eval sig, y := (.pub "$y" : GTerm).eval sig, z := (.pub "$z" : GTerm).eval sig } : R.Vars), [1, 3, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "$x") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "$y") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "$z") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨(by native_decide : Tamarin.isPub ((.pub "$x" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$y" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$z" : GTerm).eval sig) = true)⟩)

theorem linear : Linear Action s4 := linear_of_nodup s4 (by native_decide)
theorem restrictions_hold : Restrictions s4 := Restrictions.of_eval s4 (by native_decide)

/-! ## A sub-sum -/

/-- `x` and `y` are `madd` sums, and the elements of `x` are a shorter sublist (at least two) of
    those of `y`. -/
def subSumB (x y : Bytes) : Bool :=
  match x.view? AppF, y.view? AppF with
  | some vx, some vy => vx.sym == "madd" && vy.sym == "madd" && 2 ≤ vx.args.length &&
      vx.args.length < vy.args.length && vx.args.isSublist vy.args
  | _, _ => false

theorem sub_of_subSumB {x y : Bytes} (h : subSumB x y = true) : StrictSubtermAC ["madd"] x y := by
  unfold subSumB at h
  split at h
  · next vx vy hx hy =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isSublist_iff_sublist] at h
    obtain ⟨⟨⟨⟨hfx, hfy⟩, h2⟩, hl⟩, hs⟩ := h
    rw [eq_node_of_view' hx, hfx]
    exact .sum (by simp) (by rw [hy, ← hfy]) h2 hl hs
  · cases h

/-- The step's action `A(a, b)`: `a = madd($x, $y)` is a sub-sum of `b = madd($x, $y, $z)`. -/
theorem shape : (actionsOf (A := Action) s4).any (fun p => match p.2 with
    | .user (.A a b) => subSumB a b | _ => false) = true := by native_decide

theorem witness : ∃ a b i, ActionAt s4 i (LAction.user (Action.A a b)) ∧ StrictSubtermAC ["madd"] a b := by
  obtain ⟨⟨i, act⟩, hp, hs⟩ := List.any_eq_true.1 shape
  match act, hs with
  | .user (.A a b), hs => exact ⟨a, b, i, (actionAt_iff s4 i _).2 hp, sub_of_subSumB hs⟩

end ContraSubAC.Witness

namespace ContraSubAC

/-- Tamarin: `sub_exists (exists-trace): verified`. -/
theorem sub_exists_proof : sub_exists := by
  obtain ⟨a, b, i, hi, hs⟩ := Witness.witness
  exact ⟨Witness.s4, Witness.r4, Witness.linear, Witness.restrictions_hold, a, b, i, hi, hs⟩

/-- Tamarin: `no_sub (all-traces): falsified - found trace`. -/
theorem no_sub_refutation : ¬ no_sub := by
  intro h
  obtain ⟨a, b, i, hi, hs⟩ := Witness.witness
  exact h Witness.s4 Witness.r4 Witness.linear Witness.restrictions_hold a b i hi hs

end ContraSubAC
