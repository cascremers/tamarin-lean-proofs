/-
  Lean checks the following traces found with `--auto-sources`.
  `Session_key_honest_setup` (verified (15 steps)), `noninjectiveagreement_A` (falsified - found trace (10 steps)), `injectiveagreement_A` (falsified - found trace (16 steps))
  of `examples/features/auto-sources/spore/AS_RPC.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.AS_RPC.Theory

namespace AndrewSecureRPC.Replay_Session_key_honest_setup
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
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig } : A_1.Vars), [6])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 14], .fresh 4]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$A", .app "snd" [.sent 17]]) _ (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 14 : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [19, 6])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 14) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i8 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 14], .fresh 20]], .fresh 4] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 23) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, na := (.fresh 14 : GTerm).eval sig, xnb := (.fresh 20 : GTerm).eval sig } : A_2.Vars), [6, 16, 25])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 20) (by native_decide)⟩)
def i10 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i11 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 8 : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [13, 6])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i12 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 8], .fresh 33]], .fresh 4] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 36) _ (by native_decide))
def i13 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, na := (.fresh 8 : GTerm).eval sig, xnb := (.fresh 33 : GTerm).eval sig } : A_2.Vars), [6, 10, 38])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 33) (by native_decide)⟩)
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 33]], .fresh 4] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 41) _ (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, xna := (.fresh 8 : GTerm).eval sig, nb := (.fresh 33 : GTerm).eval sig } : B_2.Vars), [35, 43, 6])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 33 : GTerm).eval sig) = true)⟩)
def i16 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 45, .fresh 44]], .fresh 4] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 47) _ (by native_decide))
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 29], .fresh 0]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "$A", .app "snd" [.sent 32]]) _ (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 29 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [51, 2])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i19 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 29], .fresh 52]], .fresh 0] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 55) _ (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 29 : GTerm).eval sig, xnb := (.fresh 52 : GTerm).eval sig } : A_2.Vars), [2, 31, 57])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 29 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 52) (by native_decide)⟩)
def i21 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 52]], .fresh 0] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.sent 60) _ (by native_decide))
def i22 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 29 : GTerm).eval sig, nb := (.fresh 52 : GTerm).eval sig } : B_2.Vars), [54, 62, 2])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 52 : GTerm).eval sig) = true)⟩)
def i23 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 4 : GTerm).eval sig, nsk := (.fresh 45 : GTerm).eval sig, nnb := (.fresh 44 : GTerm).eval sig, na := (.fresh 14 : GTerm).eval sig, xnb := (.fresh 20 : GTerm).eval sig } : A_3.Vars), [6, 49, 27])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 45) (by native_decide), GTerm.isNormal_eval sig (.fresh 44) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 20) (by native_decide)⟩)

theorem reachable : s23.Reachable transition := r23

theorem linear : Linear Action s23 := linear_of_nodup s23 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s23 := Restrictions.of_eval s23 (by native_decide)
theorem proof : AndrewSecureRPC.Session_key_honest_setup := ⟨s23, reachable, linear, restrictions_hold, (AndrewSecureRPC.Session_key_honest_setup.deep_iff s23).2 (TamarinDyLean.ev_true (actAt_iff s23) (by native_decide))⟩
end AndrewSecureRPC.Replay_Session_key_honest_setup

namespace AndrewSecureRPC.Replay_noninjectiveagreement_A
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "senc" [.app "pair" [.pub "1", .fresh 8], .fresh 0]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$B", .app "snd" [.sent 11]]) _ (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$B" : GTerm).eval sig, xna := (.fresh 8 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig } : B_1.Vars), [13, 3])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "$B") (by native_decide), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 8], .fresh 14]], .fresh 0] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 17) _ (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 8 : GTerm).eval sig, xnb := (.fresh 14 : GTerm).eval sig } : A_2.Vars), [2, 10, 19])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 14) (by native_decide)⟩)
def i8 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 14]], .fresh 0] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 22) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$B" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 8 : GTerm).eval sig, nb := (.fresh 14 : GTerm).eval sig } : B_2.Vars), [16, 24, 3])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨GTerm.isNormal_eval sig (.pub "$B") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i10 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 26, .fresh 25]], .fresh 0] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 28) _ (by native_decide))
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 4], .fresh 0]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "$A", .app "snd" [.sent 7]]) _ (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [32, 2])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i13 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 4], .fresh 33]], .fresh 0] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 36) _ (by native_decide))
def i14 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 33 : GTerm).eval sig } : A_2.Vars), [2, 6, 38])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 33) (by native_decide)⟩)
def i15 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, nsk := (.fresh 26 : GTerm).eval sig, nnb := (.fresh 25 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 33 : GTerm).eval sig } : A_3.Vars), [2, 30, 40])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 26) (by native_decide), GTerm.isNormal_eval sig (.fresh 25) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 33) (by native_decide)⟩)

theorem reachable : s15.Reachable transition := r15

theorem linear : Linear Action s15 := linear_of_nodup s15 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s15 := Restrictions.of_eval s15 (by native_decide)
theorem refutation : ¬ AndrewSecureRPC.noninjectiveagreement_A := fun h => TamarinDyLean.ev_false (actAt_iff s15) (by native_decide) ((AndrewSecureRPC.noninjectiveagreement_A.deep_iff s15).1 (h s15 reachable linear restrictions_hold))
end AndrewSecureRPC.Replay_noninjectiveagreement_A

namespace AndrewSecureRPC.Replay_injectiveagreement_A
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : Create_Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 4], .fresh 0]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "$A", .app "snd" [.sent 7]]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 10], .fresh 0]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "$A", .app "snd" [.sent 13]]) _ (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 10 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [15, 2])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 10], .fresh 16]], .fresh 0] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 19) _ (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 10 : GTerm).eval sig, xnb := (.fresh 16 : GTerm).eval sig } : A_2.Vars), [2, 12, 21])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 16) (by native_decide)⟩)
def i9 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 4 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [9, 2])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 4) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i10 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 4], .fresh 25]], .fresh 0] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 28) _ (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 25 : GTerm).eval sig } : A_2.Vars), [2, 6, 30])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 25) (by native_decide)⟩)
def i12 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig } : A_1.Vars), [2])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true)⟩)
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .fresh 34], .fresh 0]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "$A", .app "snd" [.sent 37]]) _ (by native_decide))
def i14 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, xna := (.fresh 34 : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : B_1.Vars), [39, 2])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 34) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i15 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.app "succ" [.fresh 34], .fresh 40]], .fresh 0] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 43) _ (by native_decide))
def i16 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, na := (.fresh 34 : GTerm).eval sig, xnb := (.fresh 40 : GTerm).eval sig } : A_2.Vars), [2, 36, 45])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 34 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 40) (by native_decide)⟩)
def i17 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .app "succ" [.fresh 40]], .fresh 0] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.sent 48) _ (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ x := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, xna := (.fresh 34 : GTerm).eval sig, nb := (.fresh 40 : GTerm).eval sig } : B_2.Vars), [42, 50, 2])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 34) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 40 : GTerm).eval sig) = true)⟩)
def i19 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 52, .fresh 51]], .fresh 0] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 54) _ (by native_decide))
def i20 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 52, .fresh 51]], .fresh 0] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.sent 54) _ (by native_decide))
def i21 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, nsk := (.fresh 52 : GTerm).eval sig, nnb := (.fresh 51 : GTerm).eval sig, na := (.fresh 10 : GTerm).eval sig, xnb := (.fresh 16 : GTerm).eval sig } : A_3.Vars), [2, 58, 23])⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 52) (by native_decide), GTerm.isNormal_eval sig (.fresh 51) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 16) (by native_decide)⟩)
def i22 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, sk := (.fresh 0 : GTerm).eval sig, nsk := (.fresh 52 : GTerm).eval sig, nnb := (.fresh 51 : GTerm).eval sig, na := (.fresh 4 : GTerm).eval sig, xnb := (.fresh 25 : GTerm).eval sig } : A_3.Vars), [2, 56, 32])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 52) (by native_decide), GTerm.isNormal_eval sig (.fresh 51) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 25) (by native_decide)⟩)

theorem reachable : s22.Reachable transition := r22

theorem linear : Linear Action s22 := linear_of_nodup s22 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s22 := Restrictions.of_eval s22 (by native_decide)
theorem refutation : ¬ AndrewSecureRPC.injectiveagreement_A := fun h => TamarinDyLean.ev_false (actAt_iff s22) (by native_decide) ((AndrewSecureRPC.injectiveagreement_A.deep_iff s22).1 (h s22 reachable linear restrictions_hold))
end AndrewSecureRPC.Replay_injectiveagreement_A

namespace AndrewSecureRPC

theorem Session_key_honest_setup_proof : Session_key_honest_setup := Replay_Session_key_honest_setup.proof
theorem noninjectiveagreement_A_refutation : ¬ noninjectiveagreement_A := Replay_noninjectiveagreement_A.refutation
theorem injectiveagreement_A_refutation : ¬ injectiveagreement_A := Replay_injectiveagreement_A.refutation

end AndrewSecureRPC
