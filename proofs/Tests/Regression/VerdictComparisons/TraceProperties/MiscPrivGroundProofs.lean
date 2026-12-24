/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/MiscPrivGround.spthy`; scan 2, track misc).

  Tamarin (`--prove`, default options): `got_reach (exists-trace): falsified - no trace found`,
  `got_never (all-traces): verified`. Both are wrong: the attacker builds `c(z)` (public `c`,
  public constant `z`) and applies the public `d`, and `d(c(z)) = g(z)`, so it knows the term
  `g(z)` with the private `g`, sends it, and rule `Check` logs `Got()`.

  Tamarin's proof of `got_reach` is `solve( !KU( g(z) ) @ #vk )` with no case: none of its intruder
  rules derives `g(z)`. Tamarin gives construction rules for private right-hand sides
  (`privateConstructorRules`, `Theory/Tools/IntruderRules.hs`) only to private constants (arity 0),
  and it does not derive `g(z)` either when the protocol sends `c(z)` or fresh values, nor, with the
  equation `d(c(x), x) = g(z)`, when the protocol sends `c(~s)` and `~s` (checked with variants of
  this theory). With the non-ground `[convergent]` equation `d(c(x)) = g(x)` and `c(~s)` sent by the
  protocol, Tamarin does find `g(~s)`; for `g(z)` built from `c(z)` it does not (`MiscPrivConv`). With a private constant `k` instead of `g(z)`, Tamarin finds the trace.

  The trace (built by hand, in the replay's form): the attacker sends `g(z)`, derived as
  `d(c(z))` (`Deriv`), then `Check` fires.
-/
import Regression.VerdictComparisons.TraceProperties.MiscPrivGround

namespace MiscPrivGround.Contra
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
theorem got_reach_proof : MiscPrivGround.got_reach :=
  ⟨s2, reachable, linear, restrictions_hold,
    (MiscPrivGround.got_reach.deep_iff s2).2 (TamarinDyLean.ev_true (actAt_iff s2) (by native_decide))⟩

/-- Tamarin: `got_never (all-traces): verified`. -/
theorem got_never_refutation : ¬ MiscPrivGround.got_never := fun h =>
  TamarinDyLean.ev_false (actAt_iff s2) (by native_decide)
    ((MiscPrivGround.got_never.deep_iff s2).1 (h s2 reachable linear restrictions_hold))

end MiscPrivGround.Contra
