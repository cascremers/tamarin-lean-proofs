/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/ContraReuseExists.spthy`).

  Tamarin reports the exists-trace lemma `reachable` as falsified (no trace found), but
  Lean proves it. Tamarin's search for a trace assumes the `[reuse]` lemma `bad`, which it
  falsifies itself (Tamarin issue #454). `bad`'s counterexample, one instance of rule
  `A`, is a witness of `reachable`.

  The trace is the replay's (`spthy2lean replay`) of Tamarin's counterexample to `bad`.
-/
import Regression.VerdictComparisons.TraceProperties.ContraReuseExists

namespace ContraReuseExists.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : A.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)

theorem reachable : s1.Reachable transition := r1

theorem linear : Linear Action s1 := linear_of_nodup s1 (by native_decide)

/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s1 := Restrictions.of_eval s1 (by native_decide)
theorem refutation : ¬ ContraReuseExists.bad := fun h => TamarinDyLean.ev_false (actAt_iff s1) (by native_decide) ((ContraReuseExists.bad.deep_iff s1).1 (h s1 reachable linear restrictions_hold))

/-- Tamarin: `reachable (exists-trace): falsified - no trace found`. -/
theorem reachable_proof : ContraReuseExists.reachable :=
  ⟨s1, reachable, linear, restrictions_hold,
    (ContraReuseExists.reachable.deep_iff s1).2 (TamarinDyLean.ev_true (actAt_iff s1) (by native_decide))⟩

end ContraReuseExists.Replay
