/-
  Lean checks the following traces found with `--auto-sources`.
  `executability` (verified (12 steps))
  of `examples/features/auto-sources/spore/Nssk.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.Nssk.Theory

namespace Nssk.Replay_executability
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$B" : GTerm).eval sig } : Init.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$A" : GTerm).eval sig } : Init.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ kas := (.fresh 3 : GTerm).eval sig, A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : A_to_S.Vars), [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨(by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .fresh 6]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "1", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "snd" [.app "snd" [.app "snd" [.sent 9]]]]]]) _ (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, y := (.pub "$B" : GTerm).eval sig, na := (.fresh 6 : GTerm).eval sig, kas := (.fresh 3 : GTerm).eval sig, kbs := (.fresh 0 : GTerm).eval sig } : S_to_A.Vars), [11, 5, 2])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.pub "$B") (by native_decide), GTerm.isNormal_eval sig (.fresh 6) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 6, .app "pair" [.pub "$B", .app "pair" [.fresh 12, .app "senc" [.app "pair" [.pub "3", .app "pair" [.fresh 12, .pub "$A"]], .fresh 0]]]]], .fresh 3] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 15) _ (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kas := (.fresh 3 : GTerm).eval sig, na := (.fresh 6 : GTerm).eval sig, kab := (.fresh 12 : GTerm).eval sig, mb := (.app "senc" [.app "pair" [.pub "3", .app "pair" [.fresh 12, .pub "$A"]], .fresh 0] : GTerm).eval sig } : A_to_B_1.Vars), [8, 5, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 12) (by native_decide), GTerm.isNormal_eval sig (.app "senc" [.app "pair" [.pub "3", .app "pair" [.fresh 12, .pub "$A"]], .fresh 0]) (by native_decide)⟩)
def i8 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "pair" [.fresh 12, .pub "$A"]], .fresh 0] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 20) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ kbs := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kab := (.fresh 12 : GTerm).eval sig, x := (.pub "$A" : GTerm).eval sig } : B_from_A1.Vars), [2, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 12) (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide)⟩)
def i10 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .fresh 23], .fresh 12] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 26) _ (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kas := (.fresh 3 : GTerm).eval sig, na := (.fresh 6 : GTerm).eval sig, kab := (.fresh 12 : GTerm).eval sig, mb := (.app "senc" [.app "pair" [.pub "3", .app "pair" [.fresh 12, .pub "$A"]], .fresh 0] : GTerm).eval sig, nb := (.fresh 23 : GTerm).eval sig } : A_to_B_2.Vars), [19, 5, 28])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 3 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 12) (by native_decide), GTerm.isNormal_eval sig (.app "senc" [.app "pair" [.pub "3", .app "pair" [.fresh 12, .pub "$A"]], .fresh 0]) (by native_decide), GTerm.isNormal_eval sig (.fresh 23) (by native_decide)⟩)
def i12 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "5", .app "dec" [.fresh 23]], .fresh 12] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 30) _ (by native_decide))
def i13 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kbs := (.fresh 0 : GTerm).eval sig, nb := (.fresh 23 : GTerm).eval sig, kab := (.fresh 12 : GTerm).eval sig } : B_from_A2.Vars), [25, 2, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 23 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 12) (by native_decide)⟩)

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear Action s13 := linear_of_nodup s13 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s13 := Restrictions.of_eval s13 (by native_decide)
theorem proof : Nssk.executability := ⟨s13, reachable, linear, restrictions_hold, (Nssk.executability.deep_iff s13).2 (TamarinDyLean.ev_true (actAt_iff s13) (by native_decide))⟩
end Nssk.Replay_executability

namespace Nssk

theorem executability_proof : executability := Replay_executability.proof

end Nssk
