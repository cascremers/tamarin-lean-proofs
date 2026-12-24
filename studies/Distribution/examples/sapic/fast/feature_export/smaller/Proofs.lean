/-
  Design document §16.w (D70, D99): `Ahappens` of `examples/sapic/fast/feature-export/smaller.spthy`,
  an exists-trace lemma that Tamarin verifies, on the trace of the replay (design document §14,
  item 25), for Tamarin's translation of the process (D99). The replay cannot prove it: the
  restriction `Restr_ifSmallerxy_0_11_1` (`Restr_…(x, x.1) ==> Ex z. x = z ++ x.1`, from the
  process's `if Smaller(x, y)`) needs a witness `z` modulo AC, which `TamarinDyLean.ev` does not
  search. On the trace, its one action is `Restr_…('?x' ++ '?z', '?x')`, with `z = '?z'`.
-/
import Distribution.examples.sapic.fast.feature_export.smaller.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace SmallerSyntax

namespace Witness

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?x") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "union" [.pub "?x", .pub "?z"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "union" [.pub "?x", .pub "?z"]) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Init.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (trivial)
def i4 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig } : inx_0_.Vars), [5, 1])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (GTerm.isNormal_eval sig (.pub "?x") (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig, «y.1» := (.app "union" [.pub "?x", .pub "?z"] : GTerm).eval sig } : iny_0_1.Vars), [7, 3])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.app "union" [.pub "?x", .pub "?z"]) (by native_decide)⟩)
def i6 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig, «y.1» := (.app "union" [.pub "?x", .pub "?z"] : GTerm).eval sig } : ifSmallerxy_0_11.Vars), [9])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.app "union" [.pub "?x", .pub "?z"]) (by native_decide)⟩)
def i7 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ «x.1» := (.pub "?x" : GTerm).eval sig, «y.1» := (.app "union" [.pub "?x", .pub "?z"] : GTerm).eval sig } : eventA_0_111.Vars), [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.app "union" [.pub "?x", .pub "?z"]) (by native_decide)⟩)

theorem reachable : s7.Reachable transition := r7

theorem linear : Linear Action s7 := linear_of_nodup s7 (by native_decide)

end Witness

/-- The restrictions on the replayed trace: `z = '?z'` for the action of the `if`; the other two
by the evaluation. -/
theorem restrictions_hold : Restrictions Witness.s7 := by
  refine ⟨?_, (Restr_ifSmallerxy_1_11_1.deep_iff _).2 (TamarinDyLean.ev_true (actAt_iff _) (by native_decide)),
    (single_session.deep_iff _).2 (TamarinDyLean.ev_true (actAt_iff _) (by native_decide)), trivial⟩
  unfold Restr_ifSmallerxy_0_11_1
  intro x NOW x1 _ hi
  rw [actionAt_iff] at hi
  have hall : (actionsOf (A := Action) Witness.s7).all (fun p => match p.2 with
      | .user (.Restr_ifSmallerxy_0_11_1 a b) => decide (a = app sig "union" [(.pub "?z" : GTerm).eval sig, b])
      | _ => true) = true := by native_decide
  have := List.all_eq_true.1 hall _ hi
  simp only [decide_eq_true_eq] at this
  exact ⟨_, GTerm.isNormal_eval sig (.pub "?z") (by native_decide), this⟩

theorem Ahappens_proof : Ahappens :=
  ⟨Witness.s7, Witness.reachable, Witness.linear, restrictions_hold,
    (Ahappens.deep_iff _).2 (TamarinDyLean.ev_true (actAt_iff _) (by native_decide))⟩

end SmallerSyntax
