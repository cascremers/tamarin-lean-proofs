/-
  A conflicting verdict of scan 2 (`Tests/Regression/VerdictComparisons/TraceProperties/MiscVariantAC.spthy`; track misc), fixed
  in the translation (D293); Lean now agrees with Tamarin.

  Tamarin (`--prove --no-ndc`, the pipeline's option for user AC symbols, D159):
  `generic_a (exists-trace): verified`, `generic_never_a (all-traces): falsified - found trace`,
  with the trace: the attacker sends `'a'`, `R___VARIANT_2` fires with `x = 'a'`.

  Before D293 the guard of an explicit variant (`Tamarin.Semantics.Signature.normalApps`,
  `TamarinDyLean/Semantics/Variants.lean`) compared `app sig f args` with the term as written modulo AC
  (`acNode`), and `acNode` flattened and sorted the arguments only of the builtin AC symbols
  (`union`, `xor`, `mult`), not of a user AC symbol such as `xorr`, whereas `app` sorts them
  (`mkAC`). So the guard of `R___VARIANT_2` for `xorr('c', 'a')` failed, and Lean proved
  `¬ generic_a` and `generic_never_a` (review of 2026-12-01, finding 3a). Now `acNode` flattens
  and sorts every AC symbol of the signature (`sig.ac`), and the guard holds.

  The proofs are the replay's (`spthy2lean replay`): Tamarin's trace, with the guard evaluated
  on the concrete value.
-/
import Regression.VerdictComparisons.TraceProperties.MiscVariantAC

namespace MiscVariantAC.Replay
open DY Tamarin

/-- The guard of `R___VARIANT_2` for `x = 'a'` holds: `xorr('c', 'a')` is in normal form modulo
    AC (`app sig "xorr" ['c', 'a']` sorts its arguments, and so does `acNode`). -/
theorem guard_a_true :
    Tamarin.Semantics.Signature.normalApps sig [("xorr", [Tamarin.pub "c", Tamarin.pub "a"])] = true := by
  native_decide

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "a" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.pub "a" : GTerm).eval sig } : R___VARIANT_2.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "a") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨GTerm.isNormal_eval sig (.pub "a") (by native_decide), (show Tamarin.Semantics.Signature.normalApps sig _ = true by native_decide)⟩)

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

theorem restrictions_hold : Restrictions s2 := Restrictions.of_eval s2 (by native_decide)

/-- Tamarin: `generic_a (exists-trace): verified`. -/
theorem generic_a_proof : MiscVariantAC.generic_a := ⟨s2, reachable, linear, restrictions_hold, (MiscVariantAC.generic_a.deep_iff s2).2 (TamarinDyLean.ev_true (actAt_iff s2) (by native_decide))⟩

/-- Tamarin: `generic_never_a (all-traces): falsified - found trace`. -/
theorem generic_never_a_refutation : ¬ MiscVariantAC.generic_never_a := fun h => TamarinDyLean.ev_false (actAt_iff s2) (by native_decide) ((MiscVariantAC.generic_never_a.deep_iff s2).1 (h s2 reachable linear restrictions_hold))

end MiscVariantAC.Replay
