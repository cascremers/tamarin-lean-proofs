/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/ContraNdc.spthy`): a wrong `[NDC]` declaration.

  `transform(pdec(c, k)) = dec(c, k)` does not have the No-Deconstruction-Chain property (Tamarin
  itself says so when the attribute is absent: "Function transform does not have the NDC property").
  The theory declares `transform/1 [NDC]`; Tamarin trusts the declaration (normal-form condition N14
  forbids two consecutive `transform` deconstructions) and verifies `secret`. The translation ignores
  `[NDC]` (D156). Lean refutes `secret`: the attacker applies `transform` twice to `Leak`'s output.

  The trace is the replay's (`spthy2lean replay`) of Tamarin's counterexample for the same theory
  without the attribute (Tamarin then falsifies `secret`); its rules are identical, so the trace
  definitions apply verbatim.
-/
import Regression.VerdictComparisons.TraceProperties.ContraNdc

namespace ContraNdc.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Leak.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.isend, (.fresh 0 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "transform" [.app "transform" [.sent 6]]) _ (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s2 := Restrictions.of_eval s2 (by native_decide)
/-- Tamarin (with `transform/1 [NDC]`): `secret (all-traces): verified`. -/
theorem secret_refutation : ¬ ContraNdc.secret := fun h => TamarinDyLean.ev_false (actAt_iff s2) (by native_decide) ((ContraNdc.secret.deep_iff s2).1 (h s2 reachable linear restrictions_hold))
end ContraNdc.Replay
