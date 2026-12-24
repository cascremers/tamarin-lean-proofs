/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/MiscPrivDest.spthy`; scan 2, track misc).

  `MiscPrivGround` with `d/1 [destructor]` (design document §14 item 34). Tamarin (`--prove`,
  default options): `got_reach (exists-trace): falsified - no trace found`, `got_never
  (all-traces): verified`. In Lean the attacker applies the destructor `d` to `c(z)`, which it
  built itself, since `d(c(x)) = g(z)` rewrites there (`Signature.canApply`), and learns `g(z)`.
  Tamarin's proof of `got_reach` is `solve( !KU( g(z) ) @ #vk )` with no case (as for
  `MiscPrivGround`; a destructor has no construction rule either).

  The trace (built by hand, in the replay's form): the attacker sends `g(z)`, derived as
  `d(c(z))` (`Deriv`), then `Check` fires.
-/
import Regression.VerdictComparisons.TraceProperties.MiscPrivDest

namespace MiscPrivDest.Contra
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "g" [.app "z" []] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition :=
  reachable_step r0 i1 (Deriv.sound sig s0 (.app "d" [.app "c" [.app "z" []]]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Check.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (trivial)

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

theorem restrictions_hold : Restrictions s2 := Restrictions.of_eval s2 (by native_decide)

/-- Tamarin: `got_reach (exists-trace): falsified - no trace found`. -/
theorem got_reach_proof : MiscPrivDest.got_reach :=
  ⟨s2, reachable, linear, restrictions_hold,
    (MiscPrivDest.got_reach.deep_iff s2).2 (TamarinDyLean.ev_true (actAt_iff s2) (by native_decide))⟩

/-- Tamarin: `got_never (all-traces): verified`. -/
theorem got_never_refutation : ¬ MiscPrivDest.got_never := fun h =>
  TamarinDyLean.ev_false (actAt_iff s2) (by native_decide)
    ((MiscPrivDest.got_never.deep_iff s2).1 (h s2 reachable linear restrictions_hold))

end MiscPrivDest.Contra
