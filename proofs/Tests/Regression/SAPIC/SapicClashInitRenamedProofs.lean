/-
  The twin of `SapicClashInit` (`Tests/Inputs/contradictions2/SapicClashInit.spthy`, scan 2, SAPIC track):
  the process `!(in(x); event Init(); event Got(x))` with the event `Init()` renamed `Start()`.

  Tamarin's SAPIC translation logs the action `Init()` in its own `Init` rule and restricts traces to one
  `Init()` (`single_session`). A user event `Init()` shares that action, so in `SapicClashInit` every
  trace that reaches `Got` has two `Init()` actions, and Tamarin (default options, no well-formedness
  warning) falsifies both `one_got` and `two_got`, and Lean refutes both (`SapicClashInitProofs`).
  Renaming an event does not change which events of the
  process are reachable; with `Start()` Tamarin verifies both lemmas, and Lean proves both on the
  translation below (the replay of Tamarin's trace for `two_got`, which has two `Got` events).

  A translation issue (D99 trusts the translation), not a conflict between Tamarin and Lean.
-/
import Regression.SAPIC.SapicClashInitRenamed

namespace SapicClashInitRenamed.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?x") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "?y" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?y") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Init.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (trivial)
def i4 : transition.Input := ⟨.rule ⟨1, by decide⟩, ((⟨⟩ : p_0_.Vars), [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (trivial)
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, ((⟨⟩ : p_1_.Vars), [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (trivial)
def i6 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig } : inx_0_1.Vars), [9, 1])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (GTerm.isNormal_eval sig (.pub "?x") (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig } : eventStart_0_11.Vars), [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (GTerm.isNormal_eval sig (.pub "?x") (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig } : eventGotx_0_111.Vars), [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (GTerm.isNormal_eval sig (.pub "?x") (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨2, by decide⟩, ((⟨⟩ : p_1_.Vars), [7])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (trivial)
def i10 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ «x.1» := (.pub "?y" : GTerm).eval sig } : inx_0_1.Vars), [17, 3])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (GTerm.isNormal_eval sig (.pub "?y") (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ «x.1» := (.pub "?y" : GTerm).eval sig } : eventStart_0_11.Vars), [19])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (GTerm.isNormal_eval sig (.pub "?y") (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ «x.1» := (.pub "?y" : GTerm).eval sig } : eventGotx_0_111.Vars), [21])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (GTerm.isNormal_eval sig (.pub "?y") (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear Action s12 := linear_of_nodup s12 (by native_decide)

/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s12 := Restrictions.of_eval s12 (by native_decide)
/-- Tamarin: `two_got (exists-trace): verified`. -/
theorem two_got : SapicClashInitRenamed.two_got := ⟨s12, reachable, linear, restrictions_hold, (SapicClashInitRenamed.two_got.deep_iff s12).2 (TamarinDyLean.ev_true (actAt_iff s12) (by native_decide))⟩
/-- Tamarin: `one_got (exists-trace): verified`. -/
theorem one_got : SapicClashInitRenamed.one_got :=
  ⟨s12, reachable, linear, restrictions_hold,
    (SapicClashInitRenamed.one_got.deep_iff s12).2 (TamarinDyLean.ev_true (actAt_iff s12) (by native_decide))⟩

end SapicClashInitRenamed.Replay
