/-
  Lean checks the following traces found with `--auto-sources`.
  `Session_key_honest_setup` (verified (14 steps)), `injectiveagreement_B` (falsified - found trace (7 steps)), `noninjectiveagreement_A` (falsified - found trace (9 steps)), `noninjectiveagreement_B` (falsified - found trace (7 steps))
  of `examples/features/auto-sources/spore/AS_Modified_RPC.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Theory

namespace ModifiedAndrewSecureRPC.Replay_Session_key_honest_setup
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig } : A_1.Vars), [6])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true)⟩)
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 8], .fresh 4]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$A", .app "snd" [.sent 11]]) _ (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 8 : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [13, 6])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 8], .fresh 18]], .fresh 4] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 21) _ (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, na := (.fresh 8 : GTerm).eval sig, xnb := (.fresh 18 : GTerm).eval sig } : A_2.Vars), [6, 10, 23])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 18) (by native_decide)⟩)
def i9 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 18]], .fresh 4] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 26) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, xna := (.fresh 8 : GTerm).eval sig, nb := (.fresh 18 : GTerm).eval sig } : B_2.Vars), [20, 28, 6])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 18 : GTerm).eval sig) = true)⟩)
def i11 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 30, .app "pair" [.fresh 29, .fresh 8]]], .fresh 4] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 32) _ (by native_decide))
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 14], .fresh 0]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "$A", .app "snd" [.sent 17]]) _ (by native_decide))
def i13 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 14 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [36, 2])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 14) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 14], .fresh 37]], .fresh 0] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 40) _ (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 14 : GTerm).eval sig, xnb := (.fresh 37 : GTerm).eval sig } : A_2.Vars), [2, 16, 42])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 37) (by native_decide)⟩)
def i16 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 37]], .fresh 0] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 45) _ (by native_decide))
def i17 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 14 : GTerm).eval sig, nb := (.fresh 37 : GTerm).eval sig } : B_2.Vars), [39, 47, 2])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 14) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 37 : GTerm).eval sig) = true)⟩)
def i18 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, nsk := (.fresh 30 : GTerm).eval sig, nnb := (.fresh 29 : GTerm).eval sig, na := (.fresh 8 : GTerm).eval sig, xnb := (.fresh 18 : GTerm).eval sig } : A_3.Vars), [6, 34, 25])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 18) (by native_decide)⟩)

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear Action s18 := linear_of_nodup s18 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s18 := Restrictions.of_eval s18 (by native_decide)
theorem proof : ModifiedAndrewSecureRPC.Session_key_honest_setup := ⟨s18, reachable, linear, restrictions_hold, (ModifiedAndrewSecureRPC.Session_key_honest_setup.deep_iff s18).2 (TamarinDyLean.ev_true (actAt_iff s18) (by native_decide))⟩
end ModifiedAndrewSecureRPC.Replay_Session_key_honest_setup

namespace ModifiedAndrewSecureRPC.Replay_injectiveagreement_B
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 4], .fresh 0]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "$A", .app "snd" [.sent 7]]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [9, 2])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 4], .fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 13) _ (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 10 : GTerm).eval sig } : A_2.Vars), [3, 6, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨(by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide)⟩)
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 18) _ (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, nb := (.fresh 10 : GTerm).eval sig } : B_2.Vars), [12, 20, 2])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true)⟩)

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear Action s8 := linear_of_nodup s8 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s8 := Restrictions.of_eval s8 (by native_decide)
theorem refutation : ¬ ModifiedAndrewSecureRPC.injectiveagreement_B := fun h => TamarinDyLean.ev_false (actAt_iff s8) (by native_decide) ((ModifiedAndrewSecureRPC.injectiveagreement_B.deep_iff s8).1 (h s8 reachable linear restrictions_hold))
end ModifiedAndrewSecureRPC.Replay_injectiveagreement_B

namespace ModifiedAndrewSecureRPC.Replay_noninjectiveagreement_A
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "senc" [.app "pair" [.pub "1", .fresh 4], .fresh 0]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "$B", .app "snd" [.sent 7]]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$B" : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig } : B_1.Vars), [9, 3])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.pub "$B") (by native_decide), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 4], .fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 13) _ (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 10 : GTerm).eval sig } : A_2.Vars), [2, 6, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide)⟩)
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 18) _ (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$B" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, nb := (.fresh 10 : GTerm).eval sig } : B_2.Vars), [12, 20, 3])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "$B") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true)⟩)
def i9 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 22, .app "pair" [.fresh 21, .fresh 4]]], .fresh 0] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 24) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, nsk := (.fresh 22 : GTerm).eval sig, nnb := (.fresh 21 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 10 : GTerm).eval sig } : A_3.Vars), [2, 26, 17])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 22) (by native_decide), GTerm.isNormal_eval sig (.fresh 21) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide)⟩)

theorem reachable : s10.Reachable transition := r10

theorem linear : Linear Action s10 := linear_of_nodup s10 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s10 := Restrictions.of_eval s10 (by native_decide)
theorem refutation : ¬ ModifiedAndrewSecureRPC.noninjectiveagreement_A := fun h => TamarinDyLean.ev_false (actAt_iff s10) (by native_decide) ((ModifiedAndrewSecureRPC.noninjectiveagreement_A.deep_iff s10).1 (h s10 reachable linear restrictions_hold))
end ModifiedAndrewSecureRPC.Replay_noninjectiveagreement_A

namespace ModifiedAndrewSecureRPC.Replay_noninjectiveagreement_B
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 4], .fresh 0]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "$A", .app "snd" [.sent 7]]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [9, 2])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 4], .fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 13) _ (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 10 : GTerm).eval sig } : A_2.Vars), [3, 6, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨(by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide)⟩)
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 18) _ (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, nb := (.fresh 10 : GTerm).eval sig } : B_2.Vars), [12, 20, 2])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true)⟩)

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear Action s8 := linear_of_nodup s8 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s8 := Restrictions.of_eval s8 (by native_decide)
theorem refutation : ¬ ModifiedAndrewSecureRPC.noninjectiveagreement_B := fun h => TamarinDyLean.ev_false (actAt_iff s8) (by native_decide) ((ModifiedAndrewSecureRPC.noninjectiveagreement_B.deep_iff s8).1 (h s8 reachable linear restrictions_hold))
end ModifiedAndrewSecureRPC.Replay_noninjectiveagreement_B

namespace ModifiedAndrewSecureRPC

theorem Session_key_honest_setup_proof : Session_key_honest_setup := Replay_Session_key_honest_setup.proof
theorem injectiveagreement_B_refutation : ¬ injectiveagreement_B := Replay_injectiveagreement_B.refutation
theorem noninjectiveagreement_A_refutation : ¬ noninjectiveagreement_A := Replay_noninjectiveagreement_A.refutation
theorem noninjectiveagreement_B_refutation : ¬ noninjectiveagreement_B := Replay_noninjectiveagreement_B.refutation

end ModifiedAndrewSecureRPC
