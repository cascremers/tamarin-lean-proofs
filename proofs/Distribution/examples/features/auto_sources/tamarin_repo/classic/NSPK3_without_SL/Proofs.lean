/-
  Lean checks the following traces found with `--auto-sources`.
  `injective_agree` (falsified - found trace (14 steps)), `nonce_secrecy` (falsified - found trace (16 steps))
  of `examples/features/auto-sources/tamarin-repo/classic/NSPK3-without-SL.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.Theory

namespace NSPK3.Replay_injective_agree
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "$R.1" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig, ltkA := (.fresh 15 : GTerm).eval sig } : Reveal_ltk.Vars), [17])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "$R.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 15) (by native_decide)⟩)
def i6 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 ((by native_decide : Tamarin.isPub ((.pub "$R.1" : GTerm).eval sig) = true))
def i7 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig, ltkA := (.fresh 22 : GTerm).eval sig } : Reveal_ltk.Vars), [24])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨GTerm.isNormal_eval sig (.pub "$R.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 22) (by native_decide)⟩)
def i8 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ R := (.pub "$R.1" : GTerm).eval sig, pkR := (.app "pk" [.fresh 22] : GTerm).eval sig, I := (.pub "$A" : GTerm).eval sig } : I_1.Vars), [25])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isPub ((.pub "$R.1" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 22]) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true)⟩)
def i9 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.fresh 29, .pub "$A"]], .app "pk" [.fresh 0]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 32, .sent 28]]], .pub "$A"]], .sent 4]) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ R := (.pub "$R" : GTerm).eval sig, ltkR := (.fresh 0 : GTerm).eval sig, ni := (.fresh 29 : GTerm).eval sig, I := (.pub "$A" : GTerm).eval sig, pkI := (.app "pk" [.fresh 5] : GTerm).eval sig } : R_1.Vars), [2, 34, 8])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.app "pk" [.fresh 5]) (by native_decide)⟩)
def i11 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.fresh 29, .fresh 35]], .app "pk" [.fresh 5]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 38) _ (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ I := (.pub "$A" : GTerm).eval sig, R := (.pub "$R.1" : GTerm).eval sig, ni := (.fresh 29 : GTerm).eval sig, ltkI := (.fresh 5 : GTerm).eval sig, nr := (.fresh 35 : GTerm).eval sig, pkR := (.app "pk" [.fresh 15] : GTerm).eval sig } : I_2.Vars), [31, 7, 40, 18])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.pub "$R.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.fresh 5) (by native_decide), GTerm.isNormal_eval sig (.fresh 35) (by native_decide), GTerm.isNormal_eval sig (.app "pk" [.fresh 15]) (by native_decide)⟩)
def i13 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "3", .fresh 35], .app "pk" [.fresh 10]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "aenc" [.app "pair" [.pub "3", .app "snd" [.app "adec" [.sent 44, .sent 21]]], .sent 14]) _ (by native_decide))
def i14 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ R := (.pub "$R" : GTerm).eval sig, I := (.pub "$A" : GTerm).eval sig, ni := (.fresh 29 : GTerm).eval sig, nr := (.fresh 35 : GTerm).eval sig, ltkR := (.fresh 10 : GTerm).eval sig } : R_2.Vars), [37, 12, 46])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨GTerm.isNormal_eval sig (.pub "$R") (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.fresh 35) (by native_decide), GTerm.isNormal_eval sig (.fresh 10) (by native_decide)⟩)

theorem reachable : s14.Reachable transition := r14

theorem linear : Linear Action s14 := linear_of_nodup s14 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s14 := Restrictions.of_eval s14 (by native_decide)
theorem refutation : ¬ NSPK3.injective_agree := fun h => TamarinDyLean.ev_false (actAt_iff s14) (by native_decide) ((NSPK3.injective_agree.deep_iff s14).1 (h s14 reachable linear restrictions_hold))
end NSPK3.Replay_injective_agree

namespace NSPK3.Replay_nonce_secrecy
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$R.1" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$I" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isPub ((.pub "$I" : GTerm).eval sig) = true))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ R := (.pub "$R" : GTerm).eval sig, pkR := (.app "pk" [.fresh 10] : GTerm).eval sig, I := (.pub "$I" : GTerm).eval sig } : I_1.Vars), [13])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨(by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 10]) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$I" : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.fresh 15, .pub "$I"]], .app "pk" [.fresh 10]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 18) _ (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig, ltkA := (.fresh 0 : GTerm).eval sig } : Reveal_ltk.Vars), [2])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.pub "$R.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide)⟩)
def i7 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 ((by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true))
def i8 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$I" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 ((by native_decide : Tamarin.isPub ((.pub "$I" : GTerm).eval sig) = true))
def i9 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ R := (.pub "$R" : GTerm).eval sig, ltkR := (.fresh 10 : GTerm).eval sig, ni := (.fresh 15 : GTerm).eval sig, I := (.pub "$I" : GTerm).eval sig, pkI := (.app "pk" [.fresh 28] : GTerm).eval sig } : R_1.Vars), [12, 20, 31])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), GTerm.isNormal_eval sig (.fresh 15) (by native_decide), GTerm.isNormal_eval sig (.pub "$I") (by native_decide), GTerm.isNormal_eval sig (.app "pk" [.fresh 28]) (by native_decide)⟩)
def i10 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ A := (.pub "$I" : GTerm).eval sig, ltkA := (.fresh 28 : GTerm).eval sig } : Reveal_ltk.Vars), [30])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨GTerm.isNormal_eval sig (.pub "$I") (by native_decide), GTerm.isNormal_eval sig (.fresh 28) (by native_decide)⟩)
def i11 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 ((by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true))
def i12 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i13 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ R := (.pub "$R.1" : GTerm).eval sig, pkR := (.app "pk" [.fresh 0] : GTerm).eval sig, I := (.pub "$A" : GTerm).eval sig } : I_1.Vars), [3])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨(by native_decide : Tamarin.isPub ((.pub "$R.1" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 0]) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true)⟩)
def i14 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.fresh 49, .pub "$A"]], .app "pk" [.fresh 39]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 52, .sent 22]]], .pub "$A"]], .sent 43]) _ (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ R := (.pub "$R" : GTerm).eval sig, ltkR := (.fresh 39 : GTerm).eval sig, ni := (.fresh 49 : GTerm).eval sig, I := (.pub "$A" : GTerm).eval sig, pkI := (.app "pk" [.fresh 44] : GTerm).eval sig } : R_1.Vars), [41, 54, 47])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨(by native_decide : Tamarin.isPub ((.pub "$R" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 39) (by native_decide), GTerm.isNormal_eval sig (.fresh 49) (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.app "pk" [.fresh 44]) (by native_decide)⟩)
def i16 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.fresh 49, .fresh 55]], .app "pk" [.fresh 44]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 58) _ (by native_decide))
def i17 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 ((by native_decide : Tamarin.isPub ((.pub "$R.1" : GTerm).eval sig) = true))
def i18 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ A := (.pub "$R.1" : GTerm).eval sig, ltkA := (.fresh 61 : GTerm).eval sig } : Reveal_ltk.Vars), [63])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$R.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 61) (by native_decide)⟩)
def i19 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ I := (.pub "$A" : GTerm).eval sig, R := (.pub "$R.1" : GTerm).eval sig, ni := (.fresh 49 : GTerm).eval sig, ltkI := (.fresh 44 : GTerm).eval sig, nr := (.fresh 55 : GTerm).eval sig, pkR := (.app "pk" [.fresh 61] : GTerm).eval sig } : I_2.Vars), [51, 46, 60, 64])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (⟨GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.pub "$R.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 49) (by native_decide), GTerm.isNormal_eval sig (.fresh 44) (by native_decide), GTerm.isNormal_eval sig (.fresh 55) (by native_decide), GTerm.isNormal_eval sig (.app "pk" [.fresh 61]) (by native_decide)⟩)
def i20 : transition.Input := ⟨.isend, (.fresh 55 : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "snd" [.app "adec" [.sent 71, .sent 67]]) _ (by native_decide))
def i21 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.fresh 15, .fresh 55]], .app "pk" [.fresh 5]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 36, .sent 38]]], .app "snd" [.app "adec" [.sent 71, .sent 67]]]], .sent 9]) _ (by native_decide))
def i22 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ I := (.pub "$I" : GTerm).eval sig, R := (.pub "$R" : GTerm).eval sig, ni := (.fresh 15 : GTerm).eval sig, ltkI := (.fresh 5 : GTerm).eval sig, nr := (.fresh 55 : GTerm).eval sig, pkR := (.app "pk" [.fresh 23] : GTerm).eval sig } : I_2.Vars), [17, 7, 75, 26])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨GTerm.isNormal_eval sig (.pub "$I") (by native_decide), GTerm.isNormal_eval sig (.pub "$R") (by native_decide), GTerm.isNormal_eval sig (.fresh 15) (by native_decide), GTerm.isNormal_eval sig (.fresh 5) (by native_decide), GTerm.isNormal_eval sig (.fresh 55) (by native_decide), GTerm.isNormal_eval sig (.app "pk" [.fresh 23]) (by native_decide)⟩)
def i23 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "3", .fresh 55], .app "pk" [.fresh 23]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.sent 79) _ (by native_decide))
def i24 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ R := (.pub "$R" : GTerm).eval sig, I := (.pub "$A" : GTerm).eval sig, ni := (.fresh 49 : GTerm).eval sig, nr := (.fresh 55 : GTerm).eval sig, ltkR := (.fresh 23 : GTerm).eval sig } : R_2.Vars), [57, 25, 81])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (⟨GTerm.isNormal_eval sig (.pub "$R") (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 49) (by native_decide), GTerm.isNormal_eval sig (.fresh 55) (by native_decide), GTerm.isNormal_eval sig (.fresh 23) (by native_decide)⟩)
def i25 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ A := (.pub "$R" : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, m := (.fresh 55 : GTerm).eval sig } : Secrecy_claim.Vars), [83])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (⟨GTerm.isNormal_eval sig (.pub "$R") (by native_decide), GTerm.isNormal_eval sig (.pub "$A") (by native_decide), GTerm.isNormal_eval sig (.fresh 55) (by native_decide)⟩)

theorem reachable : s25.Reachable transition := r25

theorem linear : Linear Action s25 := linear_of_nodup s25 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s25 := Restrictions.of_eval s25 (by native_decide)
theorem refutation : ¬ NSPK3.nonce_secrecy := fun h => TamarinDyLean.ev_false (actAt_iff s25) (by native_decide) ((NSPK3.nonce_secrecy.deep_iff s25).1 (h s25 reachable linear restrictions_hold))
end NSPK3.Replay_nonce_secrecy

namespace NSPK3

theorem injective_agree_refutation : ¬ injective_agree := Replay_injective_agree.refutation
theorem nonce_secrecy_refutation : ¬ nonce_secrecy := Replay_nonce_secrecy.refutation

end NSPK3
