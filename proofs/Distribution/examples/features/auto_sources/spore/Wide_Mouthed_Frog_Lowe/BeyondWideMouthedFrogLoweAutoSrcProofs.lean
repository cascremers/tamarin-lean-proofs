/-
  Lean checks the following traces found with `--auto-sources`.
  `injectiveagreement_S` (falsified - found trace (9 steps))
  of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Theory

namespace WmFrogLowe.Replay_injectiveagreement_S
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$X" : GTerm).eval sig } : Init.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$X" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$X.1" : GTerm).eval sig } : Init.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isPub ((.pub "$X.1" : GTerm).eval sig) = true))
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ kas := (.fresh 0 : GTerm).eval sig, A := (.pub "$X" : GTerm).eval sig, B := (.pub "$X.1" : GTerm).eval sig } : A_to_S.Vars), [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨(by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$X" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$X.1" : GTerm).eval sig) = true)⟩)
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$X.1", .fresh 7]]], .fresh 0]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$X", .app "snd" [.sent 10]]) _ (by native_decide))
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$X.1", .fresh 7]]], .fresh 0]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "$X", .app "snd" [.sent 10]]) _ (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$X.1" : GTerm).eval sig } : Init.Vars), [])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 ((by native_decide : Tamarin.isPub ((.pub "$X.1" : GTerm).eval sig) = true))
def i7 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ a := (.pub "$X" : GTerm).eval sig, ta := (.fresh 6 : GTerm).eval sig, b := (.pub "$X.1" : GTerm).eval sig, kab := (.fresh 7 : GTerm).eval sig, kas := (.fresh 0 : GTerm).eval sig, kbs := (.fresh 15 : GTerm).eval sig } : S_to_B.Vars), [14, 2, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨GTerm.isNormal_eval sig (.pub "$X") (by native_decide), GTerm.isNormal_eval sig (.fresh 6) (by native_decide), GTerm.isNormal_eval sig (.pub "$X.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 7) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 15 : GTerm).eval sig) = true)⟩)
def i8 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ a := (.pub "$X" : GTerm).eval sig, ta := (.fresh 6 : GTerm).eval sig, b := (.pub "$X.1" : GTerm).eval sig, kab := (.fresh 7 : GTerm).eval sig, kas := (.fresh 0 : GTerm).eval sig, kbs := (.fresh 3 : GTerm).eval sig } : S_to_B.Vars), [12, 2, 5])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "$X") (by native_decide), GTerm.isNormal_eval sig (.fresh 6) (by native_decide), GTerm.isNormal_eval sig (.pub "$X.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 7) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true)⟩)

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear Action s8 := linear_of_nodup s8 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s8 := Restrictions.of_eval s8 (by native_decide)
theorem refutation : ¬ WmFrogLowe.injectiveagreement_S := fun h => TamarinDyLean.ev_false (actAt_iff s8) (by native_decide) ((WmFrogLowe.injectiveagreement_S.deep_iff s8).1 (h s8 reachable linear restrictions_hold))
end WmFrogLowe.Replay_injectiveagreement_S

namespace WmFrogLowe

theorem injectiveagreement_S_refutation : ¬ injectiveagreement_S := Replay_injectiveagreement_S.refutation

end WmFrogLowe
