/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/ContraReuseAll.spthy`).

  Tamarin reports `never` as verified, but it is false: Lean refutes it. Tamarin proves
  `never` assuming the `[reuse]` lemma `bad`, which it falsifies itself (Tamarin issue
  #454). The translated lemmas are unconditional, so `bad`'s counterexample, one
  instance of rule `A`, refutes `never` too.

  The trace is the replay's (`spthy2lean replay`) of Tamarin's counterexample to `bad`.
-/
import Regression.VerdictComparisons.TraceProperties.ContraReuseAll

namespace ContraReuseAll.Replay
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
theorem refutation : ¬ ContraReuseAll.bad := fun h => TamarinDyLean.ev_false (actAt_iff s1) (by native_decide) ((ContraReuseAll.bad.deep_iff s1).1 (h s1 reachable linear restrictions_hold))

/-- Tamarin: `never (all-traces): verified`. -/
theorem never_refutation : ¬ ContraReuseAll.never := fun h =>
  TamarinDyLean.ev_false (actAt_iff s1) (by native_decide)
    ((ContraReuseAll.never.deep_iff s1).1 (h s1 reachable linear restrictions_hold))

end ContraReuseAll.Replay
