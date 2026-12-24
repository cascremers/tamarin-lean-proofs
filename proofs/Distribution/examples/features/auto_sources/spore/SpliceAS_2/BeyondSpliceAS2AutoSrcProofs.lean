/-
  Lean checks the following traces found with `--auto-sources`.
  `Secrecy` (falsified - found trace (16 steps)), `agreement_A` (falsified - found trace (16 steps)), `injectiveagreement_A` (falsified - found trace (16 steps)), `injectiveagreement_B` (falsified - found trace (22 steps))
  of `examples/features/auto-sources/spore/SpliceAS_2.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.spore.SpliceAS_2.Theory

namespace SpliceAS_2.Replay_Secrecy
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]]) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$C" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ C := (.pub "$C" : GTerm).eval sig, ltkC := (.fresh 4 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig } : C_to_AS.Vars), [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true)⟩)
def i5 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$S" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 ((by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true))
def i6 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "AS" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 ((by native_decide : Tamarin.isPub ((.pub "AS" : GTerm).eval sig) = true))
def i7 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 ((by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true))
def i8 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig, ltk := (.fresh 20 : GTerm).eval sig } : Reveal_ltk.Vars), [22])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 20 : GTerm).eval sig) = true)⟩)
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$S", .fresh 8]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "snd" [.sent 11]]]]]]) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$C" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.fresh 8 : GTerm).eval sig, ltkAS := (.fresh 16 : GTerm).eval sig, ltkY := (.fresh 12 : GTerm).eval sig } : AS_send_key.Vars), [27, 18, 15])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨GTerm.isNormal_eval sig (.pub "$C") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 12 : GTerm).eval sig) = true)⟩)
def i11 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.pub "?n" : GTerm).eval sig, ltkAS := (.fresh 16 : GTerm).eval sig, ltkY := (.fresh 20 : GTerm).eval sig } : AS_send_key.Vars), [1, 18, 23])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.pub "?n") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 20 : GTerm).eval sig) = true)⟩)
def i12 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x.1" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.pub "?n.1" : GTerm).eval sig, ltkAS := (.fresh 16 : GTerm).eval sig, ltkY := (.fresh 12 : GTerm).eval sig } : AS_send_key.Vars), [3, 18, 15])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "?x.1") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "?n.1") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 12 : GTerm).eval sig) = true)⟩)
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 8, .app "pair" [.pub "$S", .app "pair" [.app "pk" [.fresh 12], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 8, .app "pair" [.pub "$S", .app "pk" [.fresh 12]]]]]], .fresh 16]]]]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 11]]], .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 29]]]]]]]]]]) _ (by native_decide))
def i14 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ C := (.pub "$C" : GTerm).eval sig, n1 := (.fresh 8 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, pkS := (.app "pk" [.fresh 12] : GTerm).eval sig, ltkAS := (.fresh 16 : GTerm).eval sig, ltkC := (.fresh 4 : GTerm).eval sig } : C_to_S.Vars), [35, 10, 19, 6])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 12]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true)⟩)
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "pair" [.app "aenc" [.app "pair" [.pub "4", .fresh 38], .app "pk" [.fresh 12]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "aenc" [.app "pair" [.pub "4", .fresh 38], .app "pk" [.fresh 12]]]]]], .fresh 20]]]]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 41]]]]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 41]]]]]]]]], .sent 25]]]]]]) _ (by native_decide))
def i16 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ c := (.pub "$U" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, t := (.pub "?t.1" : GTerm).eval sig, l := (.pub "?l.1" : GTerm).eval sig, n2 := (.fresh 38 : GTerm).eval sig, ltkS := (.fresh 12 : GTerm).eval sig, ltkC := (.fresh 20 : GTerm).eval sig } : S_to_AS.Vars), [43, 14])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (⟨GTerm.isNormal_eval sig (.pub "$U") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?t.1") (by native_decide), GTerm.isNormal_eval sig (.pub "?l.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 38) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 12 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 20) (by native_decide)⟩)
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .fresh 44]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 47]]]]]]) _ (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$S" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.fresh 44 : GTerm).eval sig, ltkAS := (.fresh 16 : GTerm).eval sig, ltkY := (.fresh 20 : GTerm).eval sig } : AS_send_key.Vars), [49, 18, 23])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 44) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 20 : GTerm).eval sig) = true)⟩)
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 44, .app "pair" [.pub "$U", .app "pair" [.app "pk" [.fresh 20], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 44, .app "pair" [.pub "$U", .app "pk" [.fresh 20]]]]]], .fresh 16]]]]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 47]]], .app "pair" [.pub "$U", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 31]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 51]]]]]]]]]]) _ (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ AS := (.pub "AS" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, n3 := (.fresh 44 : GTerm).eval sig, c := (.pub "$U" : GTerm).eval sig, ltkC := (.fresh 20 : GTerm).eval sig, ltkAS := (.fresh 16 : GTerm).eval sig, ltkS := (.fresh 12 : GTerm).eval sig, t := (.pub "?t.1" : GTerm).eval sig, l := (.pub "?l.1" : GTerm).eval sig, n2 := (.fresh 38 : GTerm).eval sig } : S_to_C.Vars), [53, 46, 19, 14])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (⟨GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 44 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 20) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 12 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?t.1") (by native_decide), GTerm.isNormal_eval sig (.pub "?l.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 38) (by native_decide)⟩)
def i21 : transition.Input := ⟨.isend, (.fresh 38 : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "dec" [.app "snd" [.app "snd" [.app "adec" [.app "snd" [.app "snd" [.sent 55]], .sent 25]]]]) _ (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear Action s21 := linear_of_nodup s21 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s21 := Restrictions.of_eval s21 (by native_decide)
theorem refutation : ¬ SpliceAS_2.Secrecy := fun h => TamarinDyLean.ev_false (actAt_iff s21) (by native_decide) ((SpliceAS_2.Secrecy.deep_iff s21).1 (h s21 reachable linear restrictions_hold))
end SpliceAS_2.Replay_Secrecy

namespace SpliceAS_2.Replay_agreement_A
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$C", .pub "?n"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$C", .pub "?n"]]]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]]) _ (by native_decide))
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.2", .app "pair" [.pub "$U", .pub "?n.2"]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.2", .app "pair" [.pub "$U", .pub "?n.2"]]]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$S" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "AS" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 ((by native_decide : Tamarin.isPub ((.pub "AS" : GTerm).eval sig) = true))
def i6 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$C" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 ((by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true))
def i7 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ C := (.pub "$C" : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig } : C_to_AS.Vars), [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true)⟩)
def i8 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig, y := (.pub "$C" : GTerm).eval sig, n := (.pub "?n" : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 14 : GTerm).eval sig } : AS_send_key.Vars), [1, 12, 17])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "$C") (by native_decide), GTerm.isNormal_eval sig (.pub "?n") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i9 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 ((by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true))
def i10 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig, ltk := (.fresh 24 : GTerm).eval sig } : Reveal_ltk.Vars), [26])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 24 : GTerm).eval sig) = true)⟩)
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$S", .fresh 18]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]) _ (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$C" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.fresh 18 : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 6 : GTerm).eval sig } : AS_send_key.Vars), [31, 12, 9])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "$C") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.fresh 18) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true)⟩)
def i13 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x.1" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.pub "?n.1" : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 6 : GTerm).eval sig } : AS_send_key.Vars), [3, 12, 9])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨GTerm.isNormal_eval sig (.pub "?x.1") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "?n.1") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true)⟩)
def i14 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x.2" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.pub "?n.2" : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 24 : GTerm).eval sig } : AS_send_key.Vars), [5, 12, 27])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨GTerm.isNormal_eval sig (.pub "?x.2") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.pub "?n.2") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 24 : GTerm).eval sig) = true)⟩)
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 18, .app "pair" [.pub "$S", .app "pair" [.app "pk" [.fresh 6], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 18, .app "pair" [.pub "$S", .app "pk" [.fresh 6]]]]]], .fresh 10]]]]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]], .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]) _ (by native_decide))
def i16 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ C := (.pub "$C" : GTerm).eval sig, n1 := (.fresh 18 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, pkS := (.app "pk" [.fresh 6] : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig } : C_to_S.Vars), [39, 20, 13, 16])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 18 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 6]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "pair" [.app "aenc" [.app "pair" [.pub "4", .fresh 42], .app "pk" [.fresh 6]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "aenc" [.app "pair" [.pub "4", .fresh 42], .app "pk" [.fresh 6]]]]]], .fresh 24]]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 45]]]]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 45]]]]]]]]], .sent 29]]]]]]) _ (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ c := (.pub "$U" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, t := (.pub "?t.1" : GTerm).eval sig, l := (.pub "?l.1" : GTerm).eval sig, n2 := (.fresh 42 : GTerm).eval sig, ltkS := (.fresh 6 : GTerm).eval sig, ltkC := (.fresh 24 : GTerm).eval sig } : S_to_AS.Vars), [47, 8])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$U") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?t.1") (by native_decide), GTerm.isNormal_eval sig (.pub "?l.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 42) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 24) (by native_decide)⟩)
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .fresh 48]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 51]]]]]]) _ (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$S" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.fresh 48 : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 24 : GTerm).eval sig } : AS_send_key.Vars), [53, 12, 27])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (⟨GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 48) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 24 : GTerm).eval sig) = true)⟩)
def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 48, .app "pair" [.pub "$U", .app "pair" [.app "pk" [.fresh 24], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 48, .app "pair" [.pub "$U", .app "pk" [.fresh 24]]]]]], .fresh 10]]]]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 51]]], .app "pair" [.pub "$U", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 37]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 55]]]]]]]]]]) _ (by native_decide))
def i22 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ AS := (.pub "AS" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, n3 := (.fresh 48 : GTerm).eval sig, c := (.pub "$U" : GTerm).eval sig, ltkC := (.fresh 24 : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkS := (.fresh 6 : GTerm).eval sig, t := (.pub "?t.1" : GTerm).eval sig, l := (.pub "?l.1" : GTerm).eval sig, n2 := (.fresh 42 : GTerm).eval sig } : S_to_C.Vars), [57, 50, 13, 8])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 48 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 24) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?t.1") (by native_decide), GTerm.isNormal_eval sig (.pub "?l.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 42) (by native_decide)⟩)
def i23 : transition.Input := ⟨.isend, (.app "pair" [.pub "$S", .app "pair" [.pub "$C", .app "aenc" [.app "pair" [.pub "5", .app "pair" [.pub "$S", .app "inc" [.fresh 42]]], .app "pk" [.fresh 14]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.pub "$S", .app "pair" [.pub "$C", .app "aenc" [.app "pair" [.pub "5", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "adec" [.app "snd" [.app "snd" [.sent 59]], .sent 29]]]]], .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]]) _ (by native_decide))
def i24 : transition.Input := ⟨.rule ⟨8, by decide⟩, (({ S := (.pub "$S" : GTerm).eval sig, C := (.pub "$C" : GTerm).eval sig, n2 := (.fresh 42 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, AS := (.pub "AS" : GTerm).eval sig, n1 := (.fresh 18 : GTerm).eval sig, t := (.fresh 40 : GTerm).eval sig, l := (.fresh 41 : GTerm).eval sig, pkS := (.app "pk" [.fresh 6] : GTerm).eval sig } : C_from_S.Vars), [61, 44, 16])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (⟨(by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 42 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 18 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 40 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 41 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 6]) (by native_decide)⟩)

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear Action s24 := linear_of_nodup s24 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s24 := Restrictions.of_eval s24 (by native_decide)
theorem refutation : ¬ SpliceAS_2.agreement_A := fun h => TamarinDyLean.ev_false (actAt_iff s24) (by native_decide) ((SpliceAS_2.agreement_A.deep_iff s24).1 (h s24 reachable linear restrictions_hold))
end SpliceAS_2.Replay_agreement_A

namespace SpliceAS_2.Replay_injectiveagreement_A
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$C", .pub "?n"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$C", .pub "?n"]]]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]]) _ (by native_decide))
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.2", .app "pair" [.pub "$U", .pub "?n.2"]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.2", .app "pair" [.pub "$U", .pub "?n.2"]]]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$S" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "AS" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 ((by native_decide : Tamarin.isPub ((.pub "AS" : GTerm).eval sig) = true))
def i6 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$C" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 ((by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true))
def i7 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ C := (.pub "$C" : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig } : C_to_AS.Vars), [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true)⟩)
def i8 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig, y := (.pub "$C" : GTerm).eval sig, n := (.pub "?n" : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 14 : GTerm).eval sig } : AS_send_key.Vars), [1, 12, 17])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "$C") (by native_decide), GTerm.isNormal_eval sig (.pub "?n") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i9 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 ((by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true))
def i10 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig, ltk := (.fresh 24 : GTerm).eval sig } : Reveal_ltk.Vars), [26])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (⟨(by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 24 : GTerm).eval sig) = true)⟩)
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$S", .fresh 18]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]) _ (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$C" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.fresh 18 : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 6 : GTerm).eval sig } : AS_send_key.Vars), [31, 12, 9])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "$C") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.fresh 18) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true)⟩)
def i13 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x.1" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.pub "?n.1" : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 6 : GTerm).eval sig } : AS_send_key.Vars), [3, 12, 9])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨GTerm.isNormal_eval sig (.pub "?x.1") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "?n.1") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true)⟩)
def i14 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x.2" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.pub "?n.2" : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 24 : GTerm).eval sig } : AS_send_key.Vars), [5, 12, 27])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨GTerm.isNormal_eval sig (.pub "?x.2") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.pub "?n.2") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 24 : GTerm).eval sig) = true)⟩)
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 18, .app "pair" [.pub "$S", .app "pair" [.app "pk" [.fresh 6], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 18, .app "pair" [.pub "$S", .app "pk" [.fresh 6]]]]]], .fresh 10]]]]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]], .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]) _ (by native_decide))
def i16 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ C := (.pub "$C" : GTerm).eval sig, n1 := (.fresh 18 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, pkS := (.app "pk" [.fresh 6] : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig } : C_to_S.Vars), [39, 20, 13, 16])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 18 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 6]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "pair" [.app "aenc" [.app "pair" [.pub "4", .fresh 42], .app "pk" [.fresh 6]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "aenc" [.app "pair" [.pub "4", .fresh 42], .app "pk" [.fresh 6]]]]]], .fresh 24]]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 45]]]]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.pub "?t.1", .app "pair" [.pub "?l.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 45]]]]]]]]], .sent 29]]]]]]) _ (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ c := (.pub "$U" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, t := (.pub "?t.1" : GTerm).eval sig, l := (.pub "?l.1" : GTerm).eval sig, n2 := (.fresh 42 : GTerm).eval sig, ltkS := (.fresh 6 : GTerm).eval sig, ltkC := (.fresh 24 : GTerm).eval sig } : S_to_AS.Vars), [47, 8])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$U") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?t.1") (by native_decide), GTerm.isNormal_eval sig (.pub "?l.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 42) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 24) (by native_decide)⟩)
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .fresh 48]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 51]]]]]]) _ (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$S" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.fresh 48 : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkY := (.fresh 24 : GTerm).eval sig } : AS_send_key.Vars), [53, 12, 27])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (⟨GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 48) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 24 : GTerm).eval sig) = true)⟩)
def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 48, .app "pair" [.pub "$U", .app "pair" [.app "pk" [.fresh 24], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 48, .app "pair" [.pub "$U", .app "pk" [.fresh 24]]]]]], .fresh 10]]]]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 51]]], .app "pair" [.pub "$U", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 37]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 55]]]]]]]]]]) _ (by native_decide))
def i22 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ AS := (.pub "AS" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, n3 := (.fresh 48 : GTerm).eval sig, c := (.pub "$U" : GTerm).eval sig, ltkC := (.fresh 24 : GTerm).eval sig, ltkAS := (.fresh 10 : GTerm).eval sig, ltkS := (.fresh 6 : GTerm).eval sig, t := (.pub "?t.1" : GTerm).eval sig, l := (.pub "?l.1" : GTerm).eval sig, n2 := (.fresh 42 : GTerm).eval sig } : S_to_C.Vars), [57, 50, 13, 8])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 48 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 24) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 10 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 6 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "?t.1") (by native_decide), GTerm.isNormal_eval sig (.pub "?l.1") (by native_decide), GTerm.isNormal_eval sig (.fresh 42) (by native_decide)⟩)
def i23 : transition.Input := ⟨.isend, (.app "pair" [.pub "$S", .app "pair" [.pub "$C", .app "aenc" [.app "pair" [.pub "5", .app "pair" [.pub "$S", .app "inc" [.fresh 42]]], .app "pk" [.fresh 14]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.pub "$S", .app "pair" [.pub "$C", .app "aenc" [.app "pair" [.pub "5", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "adec" [.app "snd" [.app "snd" [.sent 59]], .sent 29]]]]], .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]]) _ (by native_decide))
def i24 : transition.Input := ⟨.rule ⟨8, by decide⟩, (({ S := (.pub "$S" : GTerm).eval sig, C := (.pub "$C" : GTerm).eval sig, n2 := (.fresh 42 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, AS := (.pub "AS" : GTerm).eval sig, n1 := (.fresh 18 : GTerm).eval sig, t := (.fresh 40 : GTerm).eval sig, l := (.fresh 41 : GTerm).eval sig, pkS := (.app "pk" [.fresh 6] : GTerm).eval sig } : C_from_S.Vars), [61, 44, 16])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (⟨(by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 42 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 18 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 40 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 41 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 6]) (by native_decide)⟩)

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear Action s24 := linear_of_nodup s24 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s24 := Restrictions.of_eval s24 (by native_decide)
theorem refutation : ¬ SpliceAS_2.injectiveagreement_A := fun h => TamarinDyLean.ev_false (actAt_iff s24) (by native_decide) ((SpliceAS_2.injectiveagreement_A.deep_iff s24).1 (h s24 reachable linear restrictions_hold))
end SpliceAS_2.Replay_injectiveagreement_A

namespace SpliceAS_2.Replay_injectiveagreement_B
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]]) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$S" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "AS" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "AS" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x.1" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.pub "?n.1" : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkY := (.fresh 4 : GTerm).eval sig } : AS_send_key.Vars), [3, 10, 7])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.pub "?x.1") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "?n.1") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ U := (.pub "$U" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 ((by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true))
def i7 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ C := (.pub "$U" : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig } : C_to_AS.Vars), [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true)⟩)
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$U", .app "pair" [.pub "$S", .fresh 18]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Req", .app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$U" : GTerm).eval sig, y := (.pub "$S" : GTerm).eval sig, n := (.fresh 18 : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkY := (.fresh 4 : GTerm).eval sig } : AS_send_key.Vars), [23, 10, 7])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.fresh 18) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true)⟩)
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$U", .app "pair" [.fresh 18, .app "pair" [.pub "$S", .app "pair" [.app "pk" [.fresh 4], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$U", .app "pair" [.fresh 18, .app "pair" [.pub "$S", .app "pk" [.fresh 4]]]]]], .fresh 8]]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "AS", .app "pair" [.pub "$U", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]], .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]]]]]]]) _ (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ C := (.pub "$U" : GTerm).eval sig, n1 := (.fresh 18 : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, pkS := (.app "pk" [.fresh 4] : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig } : C_to_S.Vars), [27, 20, 11, 16])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨(by native_decide : Tamarin.isPub ((.pub "$U" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 18 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 4]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i12 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.pub "?n" : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkY := (.fresh 14 : GTerm).eval sig } : AS_send_key.Vars), [1, 10, 17])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.pub "?n") (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.fresh 28, .app "pair" [.fresh 29, .app "pair" [.app "aenc" [.app "pair" [.pub "4", .fresh 30], .app "pk" [.fresh 4]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.fresh 28, .app "pair" [.fresh 29, .app "aenc" [.app "pair" [.pub "4", .fresh 30], .app "pk" [.fresh 4]]]]]], .fresh 14]]]]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 33]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]) _ (by native_decide))
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.fresh 28, .app "pair" [.fresh 29, .app "pair" [.app "aenc" [.app "pair" [.pub "4", .fresh 30], .app "pk" [.fresh 4]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.fresh 28, .app "pair" [.fresh 29, .app "aenc" [.app "pair" [.pub "4", .fresh 30], .app "pk" [.fresh 4]]]]]], .fresh 14]]]]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 33]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]) _ (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ c := (.pub "$U" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, t := (.fresh 28 : GTerm).eval sig, l := (.fresh 29 : GTerm).eval sig, n2 := (.fresh 30 : GTerm).eval sig, ltkS := (.fresh 4 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig } : S_to_AS.Vars), [37, 6])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨GTerm.isNormal_eval sig (.pub "$U") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 28) (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 14) (by native_decide)⟩)
def i16 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ c := (.pub "$U" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, t := (.fresh 28 : GTerm).eval sig, l := (.fresh 29 : GTerm).eval sig, n2 := (.fresh 30 : GTerm).eval sig, ltkS := (.fresh 4 : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig } : S_to_AS.Vars), [39, 6])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (⟨GTerm.isNormal_eval sig (.pub "$U") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 28) (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 14) (by native_decide)⟩)
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .fresh 40]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 43]]]]]]) _ (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$S" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.fresh 40 : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkY := (.fresh 14 : GTerm).eval sig } : AS_send_key.Vars), [49, 10, 17])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (⟨GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 40) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .fresh 44]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 47]]]]]]) _ (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.pub "$S" : GTerm).eval sig, y := (.pub "$U" : GTerm).eval sig, n := (.fresh 44 : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkY := (.fresh 14 : GTerm).eval sig } : AS_send_key.Vars), [53, 10, 17])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (⟨GTerm.isNormal_eval sig (.pub "$S") (by native_decide), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 44) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true)⟩)
def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 44, .app "pair" [.pub "$U", .app "pair" [.app "pk" [.fresh 14], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 44, .app "pair" [.pub "$U", .app "pk" [.fresh 14]]]]]], .fresh 8]]]]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 47]]], .app "pair" [.pub "$U", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 55]]]]]]]]]]) _ (by native_decide))
def i22 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ AS := (.pub "AS" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, n3 := (.fresh 44 : GTerm).eval sig, c := (.pub "$U" : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkS := (.fresh 4 : GTerm).eval sig, t := (.fresh 28 : GTerm).eval sig, l := (.fresh 29 : GTerm).eval sig, n2 := (.fresh 30 : GTerm).eval sig } : S_to_C.Vars), [57, 46, 11, 6])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 44 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 14) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 28) (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide)⟩)
def i23 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 40, .app "pair" [.pub "$U", .app "pair" [.app "pk" [.fresh 14], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 40, .app "pair" [.pub "$U", .app "pk" [.fresh 14]]]]]], .fresh 8]]]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 43]]], .app "pair" [.pub "$U", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 51]]]]]]]]]]) _ (by native_decide))
def i24 : transition.Input := ⟨.rule ⟨7, by decide⟩, (({ AS := (.pub "AS" : GTerm).eval sig, S := (.pub "$S" : GTerm).eval sig, n3 := (.fresh 40 : GTerm).eval sig, c := (.pub "$U" : GTerm).eval sig, ltkC := (.fresh 14 : GTerm).eval sig, ltkAS := (.fresh 8 : GTerm).eval sig, ltkS := (.fresh 4 : GTerm).eval sig, t := (.fresh 28 : GTerm).eval sig, l := (.fresh 29 : GTerm).eval sig, n2 := (.fresh 30 : GTerm).eval sig } : S_to_C.Vars), [61, 42, 11, 6])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (⟨GTerm.isNormal_eval sig (.pub "AS") (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$S" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 40 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "$U") (by native_decide), GTerm.isNormal_eval sig (.fresh 14) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 4 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 28) (by native_decide), GTerm.isNormal_eval sig (.fresh 29) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide)⟩)

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear Action s24 := linear_of_nodup s24 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s24 := Restrictions.of_eval s24 (by native_decide)
theorem refutation : ¬ SpliceAS_2.injectiveagreement_B := fun h => TamarinDyLean.ev_false (actAt_iff s24) (by native_decide) ((SpliceAS_2.injectiveagreement_B.deep_iff s24).1 (h s24 reachable linear restrictions_hold))
end SpliceAS_2.Replay_injectiveagreement_B

namespace SpliceAS_2

theorem Secrecy_refutation : ¬ Secrecy := Replay_Secrecy.refutation
theorem agreement_A_refutation : ¬ agreement_A := Replay_agreement_A.refutation
theorem injectiveagreement_A_refutation : ¬ injectiveagreement_A := Replay_injectiveagreement_A.refutation
theorem injectiveagreement_B_refutation : ¬ injectiveagreement_B := Replay_injectiveagreement_B.refutation

end SpliceAS_2
