/-
  Lean checks the following traces found with `--auto-sources`.
  `executability` (verified (14 steps))
  of `examples/features/auto-sources/spore/Nssk_amended.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.Nssk_amended.Theory

namespace Nssk_amended.Replay_executability
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .pub "$A"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "1", .pub "$A"]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "?mb" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?mb") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$B" : GTerm).eval sig } : Init.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, kbs := (.fresh 4 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_to_A1.Vars), [1, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ X := (.pub "$A" : GTerm).eval sig } : Init.Vars), [])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i6 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ kas := (.fresh 11 : GTerm).eval sig, A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : A_to_B1.Vars), [13])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨(by native_decide : Tamarin.isFresh ((.fresh 11 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i7 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kas := (.fresh 11 : GTerm).eval sig, mb := (.pub "?mb" : GTerm).eval sig } : A_to_S.Vars), [15, 13, 3])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 11 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?mb") (by native_decide)⟩)
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "3", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "senc" [.app "pair" [.pub "2", .app "pair" [.pub "$A", .fresh 7]], .fresh 4]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "3", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 20]]]], .sent 10]]]]) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ kbs := (.fresh 4 : GTerm).eval sig, b := (.pub "$B" : GTerm).eval sig, kas := (.fresh 11 : GTerm).eval sig, a := (.pub "$A" : GTerm).eval sig, na := (.fresh 17 : GTerm).eval sig, nb := (.fresh 7 : GTerm).eval sig } : S_to_A.Vars), [6, 13, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$B") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 11 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 17) (by native_decide), GTerm.isNormal_eval sig (.fresh 7) (by native_decide)⟩)
def i10 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 17, .app "pair" [.pub "$B", .app "pair" [.fresh 23, .app "senc" [.app "pair" [.pub "5", .app "pair" [.fresh 23, .app "pair" [.fresh 7, .pub "$A"]]], .fresh 4]]]]], .fresh 11] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 25) _ (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kas := (.fresh 11 : GTerm).eval sig, na := (.fresh 17 : GTerm).eval sig, mb := (.pub "?mb" : GTerm).eval sig, kab := (.fresh 23 : GTerm).eval sig, mb2 := (.app "senc" [.app "pair" [.pub "5", .app "pair" [.fresh 23, .app "pair" [.fresh 7, .pub "$A"]]], .fresh 4] : GTerm).eval sig } : A_to_B2.Vars), [19, 13, 27])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 11 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 17 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?mb") (by native_decide), GTerm.isNormal_eval sig (.fresh 23) (by native_decide), GTerm.isNormal_eval sig (.app "senc" [.app "pair" [.pub "5", .app "pair" [.fresh 23, .app "pair" [.fresh 7, .pub "$A"]]], .fresh 4]) (by native_decide)⟩)
def i12 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "5", .app "pair" [.fresh 23, .app "pair" [.fresh 7, .pub "$A"]]], .fresh 4] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 30) _ (by native_decide))
def i13 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kbs := (.fresh 4 : GTerm).eval sig, nb := (.fresh 7 : GTerm).eval sig, kab := (.fresh 23 : GTerm).eval sig } : B_to_A2.Vars), [9, 6, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 7 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 23) (by native_decide)⟩)
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "6", .fresh 7], .fresh 23] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 35) _ (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨8, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kas := (.fresh 11 : GTerm).eval sig, na := (.fresh 17 : GTerm).eval sig, mb := (.pub "?mb" : GTerm).eval sig, kab := (.fresh 23 : GTerm).eval sig, mb2 := (.app "senc" [.app "pair" [.pub "5", .app "pair" [.fresh 23, .app "pair" [.fresh 7, .pub "$A"]]], .fresh 4] : GTerm).eval sig, nb := (.fresh 7 : GTerm).eval sig } : A_to_B3.Vars), [29, 13, 37])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 11 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 17 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?mb") (by native_decide), GTerm.isNormal_eval sig (.fresh 23) (by native_decide), GTerm.isNormal_eval sig (.app "senc" [.app "pair" [.pub "5", .app "pair" [.fresh 23, .app "pair" [.fresh 7, .pub "$A"]]], .fresh 4]) (by native_decide), GTerm.isNormal_eval sig (.fresh 7) (by native_decide)⟩)
def i16 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "7", .app "dec" [.fresh 7]], .fresh 23] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 39) _ (by native_decide))
def i17 : transition.Input := ⟨.rule ⟨9, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, kbs := (.fresh 4 : GTerm).eval sig, nb := (.fresh 7 : GTerm).eval sig, kab := (.fresh 23 : GTerm).eval sig } : B_from_A.Vars), [34, 6, 41])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 7 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 23) (by native_decide)⟩)

theorem reachable : s17.Reachable transition := r17

theorem linear : Linear Action s17 := linear_of_nodup s17 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s17 := Restrictions.of_eval s17 (by native_decide)
theorem proof : Nssk_amended.executability := ⟨s17, reachable, linear, restrictions_hold, (Nssk_amended.executability.deep_iff s17).2 (TamarinDyLean.ev_true (actAt_iff s17) (by native_decide))⟩
end Nssk_amended.Replay_executability

namespace Nssk_amended

theorem executability_proof : executability := Replay_executability.proof

end Nssk_amended
