/-
  Lean checks the following traces found with `--auto-sources`.
  `executability` (verified (14 steps))
  of `examples/features/auto-sources/spore/Yahalom-Lowe.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory

namespace YahalomLowe.Replay_executability
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$X" : GTerm).eval sig } : Init.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$X" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$X" : GTerm).eval sig } : A_1.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$X" : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$A" : GTerm).eval sig } : Init.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .fresh 3] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$A", .app "snd" [.sent 6]]) _ (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ yA := (.pub "$A" : GTerm).eval sig, yna := (.fresh 3 : GTerm).eval sig, ykbs := (.fresh 0 : GTerm).eval sig, yB := (.pub "$X" : GTerm).eval sig } : B_1.Vars), [11, 2])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 3) (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.pub "$X") (by native_decide)⟩)
def i6 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$A", .app "pair" [.fresh 3, .fresh 12]]], .fresh 0] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 15) _ (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ zA := (.pub "$A" : GTerm).eval sig, zna := (.fresh 3 : GTerm).eval sig, znb := (.fresh 12 : GTerm).eval sig, zkbs := (.fresh 0 : GTerm).eval sig, zB := (.pub "$X" : GTerm).eval sig, zkas := (.fresh 7 : GTerm).eval sig } : S_1.Vars), [17, 2, 9])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 3) (by native_decide), GTerm.isNormal_eval sig (.fresh 12) (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.pub "$X") (by native_decide), GTerm.isNormal_eval sig (.fresh 7) (by native_decide)⟩)
def i8 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ zA := (.pub "$A" : GTerm).eval sig, zB := (.pub "$X" : GTerm).eval sig, zna := (.fresh 3 : GTerm).eval sig, znb := (.fresh 12 : GTerm).eval sig, zkab := (.fresh 18 : GTerm).eval sig, zkbs := (.fresh 0 : GTerm).eval sig } : S_2.Vars), [20, 2])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.pub "$X") (by native_decide), GTerm.isNormal_eval sig (.fresh 3) (by native_decide), GTerm.isNormal_eval sig (.fresh 12) (by native_decide), GTerm.isNormal_eval sig (.fresh 18) (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide)⟩)
def i9 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.pub "$X", .app "pair" [.fresh 18, .app "pair" [.fresh 3, .fresh 12]]]], .fresh 7] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 21) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ xA := (.pub "$A" : GTerm).eval sig, xB := (.pub "$X" : GTerm).eval sig, na := (.fresh 3 : GTerm).eval sig, xkas := (.fresh 7 : GTerm).eval sig, xkab := (.fresh 18 : GTerm).eval sig, xnb := (.fresh 12 : GTerm).eval sig } : A_2.Vars), [5, 9, 25])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.pub "$X") (by native_decide), GTerm.isNormal_eval sig (.fresh 3) (by native_decide), GTerm.isNormal_eval sig (.fresh 7) (by native_decide), GTerm.isNormal_eval sig (.fresh 18) (by native_decide), GTerm.isNormal_eval sig (.fresh 12) (by native_decide)⟩)
def i11 : transition.Input := ⟨.isend, (.app "pair" [.app "senc" [.app "pair" [.pub "3", .app "pair" [.pub "$A", .fresh 18]], .fresh 0], .app "senc" [.app "pair" [.pub "4", .app "pair" [.pub "$A", .app "pair" [.pub "$X", .app "pair" [.pub "S", .fresh 12]]]], .fresh 18]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.sent 23, .sent 27]) _ (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨8, by decide⟩, (({ yB := (.pub "$X" : GTerm).eval sig, yA := (.pub "$A" : GTerm).eval sig, yna := (.fresh 3 : GTerm).eval sig, nb := (.fresh 12 : GTerm).eval sig, ykbs := (.fresh 0 : GTerm).eval sig, ykab := (.fresh 18 : GTerm).eval sig } : B_2.Vars), [14, 2, 29])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "$X") (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 3) (by native_decide), GTerm.isNormal_eval sig (.fresh 12) (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.fresh 18) (by native_decide)⟩)

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear Action s12 := linear_of_nodup s12 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s12 := Restrictions.of_eval s12 (by native_decide)
theorem proof : YahalomLowe.executability := ⟨s12, reachable, linear, restrictions_hold, (YahalomLowe.executability.deep_iff s12).2 (TamarinDyLean.ev_true (actAt_iff s12) (by native_decide))⟩
end YahalomLowe.Replay_executability

namespace YahalomLowe

theorem executability_proof : executability := Replay_executability.proof

end YahalomLowe
