/-
  Tamarin's SAPIC translation reads a user event named `Insert` as a store update
  (`Tests/Inputs/contradictions2/SapicClashInsert.spthy`, scan 2, SAPIC track).

  The process `(event Insert('k', 'fake')) | (lookup 'k' as v in event Got(v) else event Missing())`
  inserts nothing, so in the process semantics the lookup always takes its `else` branch and `Got` never
  happens. Tamarin's translation (design document §14 item 31, D99) logs the event as the action
  `Insert('k', 'fake')`, which is also the action of its own `insert` rules, and its restriction `set_in`
  lets the lookup return `'fake'`. Tamarin (default options, no well-formedness warning) verifies `got_fake`
  and falsifies `no_got`; with the event renamed `Ins` (`SapicClashInsertRenamed.spthy`) it falsifies
  `got_fake` and verifies `no_got`, and Lean proves those verdicts too (`SapicClashInsertRenamedProofs`):
  renaming an event flips both verdicts, on both sides.

  Lean agrees with Tamarin on the translation: the trace below (the replay of Tamarin's trace for
  `got_fake`) is a trace of the translated rules that satisfies the translated restrictions. This is not a
  conflict between Tamarin and Lean but a translation that differs from the process semantics, which D99
  trusts: the verdicts a user sees, and the Lean statements, are about the translation.
-/
import Regression.SAPIC.SapicClashInsert

namespace SapicClashInsert.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Init.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, ((⟨⟩ : p_0_.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (trivial)
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, ((⟨⟩ : eventInsertkfake_0_1.Vars), [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (trivial)
def i4 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ «v.1» := (.pub "fake" : GTerm).eval sig } : lookupkasv_0_2.Vars), [4])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (GTerm.isNormal_eval sig (.pub "fake") (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ «v.1» := (.pub "fake" : GTerm).eval sig } : eventGotv_0_21.Vars), [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (GTerm.isNormal_eval sig (.pub "fake") (by native_decide))

theorem reachable : s5.Reachable transition := r5

theorem linear : Linear Action s5 := linear_of_nodup s5 (by native_decide)

/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s5 := Restrictions.of_eval s5 (by native_decide)
/-- Tamarin: `got_fake (exists-trace): verified`. -/
theorem got_fake : SapicClashInsert.got_fake := ⟨s5, reachable, linear, restrictions_hold, (SapicClashInsert.got_fake.deep_iff s5).2 (TamarinDyLean.ev_true (actAt_iff s5) (by native_decide))⟩
/-- Tamarin: `no_got (all-traces): falsified - found trace`. -/
theorem no_got_refutation : ¬ SapicClashInsert.no_got := fun h =>
  TamarinDyLean.ev_false (actAt_iff s5) (by native_decide)
    ((SapicClashInsert.no_got.deep_iff s5).1 (h s5 reachable linear restrictions_hold))

end SapicClashInsert.Replay
