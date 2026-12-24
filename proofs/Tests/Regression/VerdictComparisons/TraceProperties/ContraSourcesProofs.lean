/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/ContraSources.spthy`).

  Tamarin reports `secret` as verified, but it is false: Lean refutes it. Rule `Dec` is a
  decryption oracle: the attacker sends `Enc`'s ciphertext `senc(~m, k)` to it and learns
  `~m`. Tamarin falsifies the `[sources]` lemma `typing` (that attack is its
  counterexample), yet it refines the sources of `Dec`'s output with `typing`, which
  removes the attack from the proof of `secret`.

  The trace is the replay's (`spthy2lean replay`) of Tamarin's counterexample to `typing`
  (`Gen`, `Enc`, `isend` of the ciphertext, `Dec`), extended by an `isend` of `~m`, which
  the attacker knows from `Dec`'s output (message index 9).
-/
import Regression.VerdictComparisons.TraceProperties.ContraSources

namespace ContraSources.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Gen.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ k := (.fresh 0 : GTerm).eval sig } : Enc.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.fresh 0) (by native_decide))
def i3 : transition.Input := ⟨.isend, (.app "senc" [.fresh 3, .fresh 0] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 5) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ k := (.fresh 0 : GTerm).eval sig, x := (.fresh 3 : GTerm).eval sig } : Dec.Vars), [2, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.fresh 3) (by native_decide)⟩)

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear Action s4 := linear_of_nodup s4 (by native_decide)

/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s4 := Restrictions.of_eval s4 (by native_decide)
theorem refutation : ¬ ContraSources.typing := fun h => TamarinDyLean.ev_false (actAt_iff s4) (by native_decide) ((ContraSources.typing.deep_iff s4).1 (h s4 reachable linear restrictions_hold))

def i5 : transition.Input := ⟨.isend, (.fresh 3 : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition :=
  reachable_step r4 i5 (Deriv.sound sig s4 (.sent 9) _ (by native_decide))
theorem linear5 : Linear Action s5 := linear_of_nodup s5 (by native_decide)
theorem restrictions_hold5 : Restrictions s5 := Restrictions.of_eval s5 (by native_decide)

/-- Tamarin: `secret (all-traces): verified`. -/
theorem secret_refutation : ¬ ContraSources.secret := fun h =>
  TamarinDyLean.ev_false (actAt_iff s5) (by native_decide)
    ((ContraSources.secret.deep_iff s5).1 (h s5 r5 linear5 restrictions_hold5))

end ContraSources.Replay
