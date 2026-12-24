/-
  A conflicting verdict of scan 2 (`Tests/Regression/VerdictComparisons/TraceProperties/MiscVariantBPExp.spthy`; track misc),
  fixed in the translation (D293); Lean now agrees with Tamarin.

  Tamarin (`--prove`, default options): `generic_witness (exists-trace): verified`,
  `generic_never_one (all-traces): verified`, `generic_one (exists-trace): falsified - no trace
  found`. Tamarin discards every instance of an explicit variant that is not in normal form, and
  `'g'^1` is not (`'g'^1 = 'g'`).

  Before D293 the DSL's list of symbols that may rewrite (`rewriting` in `TamarinDyLean/DSL.lean`)
  had `exp`, `mult` and `inv` only when the theory declared `diffie-hellman`; here only
  `bilinear-pairing` is declared, which brings Diffie-Hellman (design document §14 item 33). So
  `R___VARIANT_1` had no guard and fired with `x = 1`; Lean proved `generic_one` and
  `¬ generic_never_one` (review of 2026-12-01, finding 3b). Now the list comes from the builtins'
  signatures (`dh`, `bp`), and the guard of `R___VARIANT_1` is `'g'^x` in normal form, which is
  false for `x = 1`.

  The proofs: `Generic(x)` is logged only by `R___VARIANT_1` (`step_of`), whose guard is false for
  `x = 1` (evaluated on the concrete value, as the replay evaluates guards). `generic_witness` is
  the replay's trace (the attacker sends a public name `'?x'`, then `R___VARIANT_1` fires).
-/
import Regression.VerdictComparisons.TraceProperties.MiscVariantBPExp
import Distribution.Shared.SAPIC.TraceLemmas

open DY Tamarin
open Tamarin.Notation

namespace MiscVariantBPExp

#tamarin_proof_traces

#tamarin_disjointness

/-- The guard of `R___VARIANT_1` for `x = 1` is false: `'g'^1` is `'g'`. -/
theorem guard_one_false :
    Tamarin.Semantics.Signature.normalApps sig [("exp", [Tamarin.pub "g", one()])] = false := by
  native_decide

/-- Every `Generic(x)` has `x ≠ 1`. -/
theorem generic_ne_one {tr : ExecTrace} (h : tr.Reachable transition) {x : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Generic x))) : x ≠ one() := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := SapicR.step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl
  all_goals try (simp [R___VARIANT_1, R___VARIANT_2] at hm; done)
  simp only [R___VARIANT_1, List.mem_cons, Action.Generic.injEq, reduceCtorEq,
    List.not_mem_nil, or_false, false_or] at hm
  intro hx
  have hn := hst.wf.2
  rw [← hm, hx] at hn
  rw [guard_one_false] at hn
  exact Bool.false_ne_true hn

/-- Tamarin: `generic_never_one (all-traces): verified`. -/
theorem generic_never_one_proof : generic_never_one := by
  intro tr h _ _ x i hi hx
  exact generic_ne_one h hi hx

/-- Tamarin: `generic_one (exists-trace): falsified - no trace found`. -/
theorem generic_one_refutation : ¬ generic_one := by
  rintro ⟨tr, h, _, _, x, i, hi, hx⟩
  exact generic_ne_one h hi hx

end MiscVariantBPExp

namespace MiscVariantBPExp.Replay
open DY Tamarin

/-! The replay's trace for `generic_witness` (`spthy2lean replay`). -/

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig } : R___VARIANT_1.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?x") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), (show Tamarin.Semantics.Signature.normalApps sig _ = true by native_decide)⟩)

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

theorem restrictions_hold : Restrictions s2 := Restrictions.of_eval s2 (by native_decide)

/-- Tamarin: `generic_witness (exists-trace): verified`. -/
theorem generic_witness_proof : MiscVariantBPExp.generic_witness := ⟨s2, reachable, linear, restrictions_hold, (MiscVariantBPExp.generic_witness.deep_iff s2).2 (TamarinDyLean.ev_true (actAt_iff s2) (by native_decide))⟩

end MiscVariantBPExp.Replay
