/-
  The twin of `SapicClashPredEq` (`Tests/Inputs/contradictions2/SapicClashPredEqRenamed.spthy`, scan 2, SAPIC
  track): the event `Pred_Eq(x, y)` renamed `PE(x, y)`. Tamarin falsifies `got_eq` and verifies `got_neq`;
  Lean proves both on the translation with the replay of Tamarin's trace for `got_neq` (inputs `x ≠ y`).
  For `SapicClashPredEq` Tamarin and Lean give the opposite verdicts (`SapicClashPredEqProofs`).
-/
import Regression.SAPIC.SapicClashPredEqRenamed

namespace SapicClashPredEqRenamed.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "?x", .pub "?y"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "?x", .pub "?y"]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Init.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (trivial)
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, ((⟨⟩ : p_0_.Vars), [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (trivial)
def i4 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig, «y.1» := (.pub "?y" : GTerm).eval sig } : inxy_0_1.Vars), [5, 1])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "?y") (by native_decide)⟩)
def i5 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig, «y.1» := (.pub "?y" : GTerm).eval sig } : eventPExy_0_11.Vars), [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "?y") (by native_decide)⟩)
def i6 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig, «y.1» := (.pub "?y" : GTerm).eval sig } : eventGotxy_0_111.Vars), [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "?y") (by native_decide)⟩)

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear Action s6 := linear_of_nodup s6 (by native_decide)

/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s6 := Restrictions.of_eval s6 (by native_decide)
/-- Tamarin: `got_neq (exists-trace): verified`. -/
theorem got_neq : SapicClashPredEqRenamed.got_neq := ⟨s6, reachable, linear, restrictions_hold, (SapicClashPredEqRenamed.got_neq.deep_iff s6).2 (TamarinDyLean.ev_true (actAt_iff s6) (by native_decide))⟩
/-- Tamarin: `got_eq (all-traces): falsified - found trace`. -/
theorem got_eq_refutation : ¬ SapicClashPredEqRenamed.got_eq := fun h =>
  TamarinDyLean.ev_false (actAt_iff s6) (by native_decide)
    ((SapicClashPredEqRenamed.got_eq.deep_iff s6).1 (h s6 reachable linear restrictions_hold))

end SapicClashPredEqRenamed.Replay
