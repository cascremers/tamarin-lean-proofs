/-
  Beyond Tamarin (improvement item 20, D270): `slow` of
  `examples/regression/trace/seqdfsneeded.spthy`, an exists-trace lemma on which Tamarin's default
  search fails within the corpus's limits (`results/replay.tsv` status `tamarin-failure`: out of
  memory). The theory is a regression test of `--stop-on-trace=SEQDFS`: iterative deepening explores
  `3^depth` decoy cases before the 24-step trace, sequential depth-first search finds it at once.
  With that option Tamarin finds the trace in under a second; the replay (design document §9,
  `Replay(meta, graph).lean`) turned that trace into the Lean proof below, unchanged except that the
  replay's `#eval` checks are left out: the attacker sends a fresh `~x`, `gen` stores
  `Foo(<~x, ~x>)`, eighteen `AAA_hash` steps, `step_2`, three more and `finish` log `End()`.
  Listed in the historical `beyond.tsv` inventory; coverage counts the lemmas that Tamarin decides within the
  corpus's limits and default options (D80).
-/
import Distribution.examples.regression.trace.seqdfsneeded.Theory

namespace seqdfsneeded.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.random, 32⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.isend, (.fresh 0 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 1) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.fresh 0 : GTerm).eval sig } : gen.Vars), [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "pair" [.fresh 0, .fresh 0] : GTerm).eval sig } : AAA_hash.Vars), [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (GTerm.isNormal_eval sig (.app "pair" [.fresh 0, .fresh 0]) (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "pair" [.fresh 0, .fresh 0]] : GTerm).eval sig } : AAA_hash.Vars), [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (GTerm.isNormal_eval sig (.app "h" [.app "pair" [.fresh 0, .fresh 0]]) (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]] : GTerm).eval sig } : AAA_hash.Vars), [9])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]) (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]] : GTerm).eval sig } : AAA_hash.Vars), [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]) (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]] : GTerm).eval sig } : AAA_hash.Vars), [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]) (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [15])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]) (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [17])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]) (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [19])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]) (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [21])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]) (by native_decide))
def i13 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [23])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]) (by native_decide))
def i14 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [25])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]) (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [27])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]) (by native_decide))
def i16 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [29])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]) (by native_decide))
def i17 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [31])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]) (by native_decide))
def i18 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [33])⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]) (by native_decide))
def i19 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [35])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]]) (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [37])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]]]) (by native_decide))
def i21 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]]]] : GTerm).eval sig } : AAA_hash.Vars), [39])⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "h" [.app "pair" [.fresh 0, .fresh 0]]]]]]]]]]]]]]]]]]) (by native_decide))
def i22 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ x := (.fresh 0 : GTerm).eval sig } : step_2.Vars), [41])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 ((by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true))
def i23 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.fresh 0 : GTerm).eval sig } : AAA_hash.Vars), [43])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (GTerm.isNormal_eval sig (.fresh 0) (by native_decide))
def i24 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.fresh 0] : GTerm).eval sig } : AAA_hash.Vars), [45])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (GTerm.isNormal_eval sig (.app "h" [.fresh 0]) (by native_decide))
def i25 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.app "h" [.fresh 0]] : GTerm).eval sig } : AAA_hash.Vars), [47])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.fresh 0]]) (by native_decide))
def i26 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ x := (.fresh 0 : GTerm).eval sig } : finish.Vars), [49])⟩
def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition := reachable_step r25 i26 ((by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true))

theorem reachable : s26.Reachable transition := r26

theorem linear : Linear Action s26 := linear_of_nodup s26 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace (design document
   §11, item 10): the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s26 := Restrictions.of_eval s26 (by native_decide)
theorem proof : seqdfsneeded.slow := ⟨s26, reachable, linear, restrictions_hold, (seqdfsneeded.slow.deep_iff s26).2 (TamarinDyLean.ev_true (actAt_iff s26) (by native_decide))⟩
end seqdfsneeded.Replay

namespace seqdfsneeded

theorem slow_proof : slow := Replay.proof

end seqdfsneeded
