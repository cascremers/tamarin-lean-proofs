/-
  Design document §16 (D70): `Session_Key_Secrecy_PFS` of `examples/sp14/Joux_EphkRev.spthy`,
  an all-traces lemma that Tamarin falsifies, refuted on the trace of the replay (design document
  §14, items 25 and 33), as for its copy `ake/bilinear/Joux_EphkRev` (`BPJouxEphkRevReplayProofs`;
  Lake builds this module separately because the theory names coincide). The replay finds Tamarin's attack but
  cannot prove `¬ L`: the formula binds `B` and `C` in `SessionKey(A, B + C, sessKey)` below the
  multiset union, which `TamarinDyLean.ev` does not pin. Here they are given by hand.

  The attack (16 steps in Tamarin): `$A` registers twice (two long-term keys) and runs `Proto1`
  twice, with ephemeral keys `~ekA` and `~ekC`; `$B` runs `Proto1` with `~ekB`. The first session of
  `$A` runs `Proto2` with `B = '$B'` and `C = '$A'` (its own second session) and logs
  `SessionKey('$A', '$B' + '$A', em('P','P')^(~ekA*~ekB*~ekC))`. After that, the attacker reveals
  `~ekC` (`EphkReveal`) and computes the key as `em(pmult(~ekA,'P'), pmult(~ekB,'P'))^~ekC`. No
  long-term key is revealed, and the only `EphkReveal` comes after the `SessionKey` action, so no
  disjunct of the conclusion holds.
-/
import Distribution.examples.sp14.Joux_EphkRev.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Joux_EphkRev

/- The trace of the replay (`.corpus/examples/sp14/Joux_EphkRev.replay.Session_Key_Secrecy_PFS.lean`). -/
namespace Witness

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, ltkA := (.fresh 0 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, C := (.pub "$B" : GTerm).eval sig } : Proto1.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 0) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig, ltkA := (.fresh 10 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, C := (.pub "$A" : GTerm).eval sig } : Proto1.Vars), [12])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨(by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 20, .pub "P"], .app "sign" [.app "pair" [.pub "$B", .app "pair" [.app "union" [.pub "$A", .pub "$A"], .app "pmult" [.fresh 20, .pub "P"]]], .fresh 10]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.app "fst" [.sent 24], .app "snd" [.sent 24]]) _ (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, ltkA := (.fresh 15 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, C := (.pub "$B" : GTerm).eval sig } : Proto1.Vars), [17])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 15) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 27, .pub "P"], .app "sign" [.app "pair" [.pub "$A", .app "pair" [.app "union" [.pub "$A", .pub "$B"], .app "pmult" [.fresh 27, .pub "P"]]], .fresh 15]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 31], .app "snd" [.sent 31]]) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, C := (.pub "$A" : GTerm).eval sig, ekA := (.fresh 5 : GTerm).eval sig, ltkB := (.fresh 10 : GTerm).eval sig, ltkC := (.fresh 15 : GTerm).eval sig, XB := (.app "pmult" [.fresh 20, .pub "P"] : GTerm).eval sig, XC := (.app "pmult" [.fresh 27, .pub "P"] : GTerm).eval sig } : Proto2.Vars), [7, 13, 18, 26, 33])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 5 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), GTerm.isNormal_eval sig (.fresh 15) (by native_decide), GTerm.isNormal_eval sig (.app "pmult" [.fresh 20, .pub "P"]) (by native_decide), GTerm.isNormal_eval sig (.app "pmult" [.fresh 27, .pub "P"]) (by native_decide)⟩)
def i10 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.fresh 27 : GTerm).eval sig } : EphkRev.Vars), [30])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (GTerm.isNormal_eval sig (.fresh 27) (by native_decide))
def i11 : transition.Input := ⟨.isend, (.app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 5, .app "mult" [.fresh 20, .fresh 27]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "exp" [.app "em" [.app "fst" [.sent 9], .app "fst" [.sent 24]], .sent 36]) _ (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear Action s11 := linear_of_nodup s11 (by native_decide)

end Witness

/-- The theory has no restrictions. -/
theorem restrictions_hold : Restrictions Witness.s11 :=
  Restrictions.of_eval Witness.s11 (by native_decide)

/-- `B = '$B'` and `C = '$A'` for the action `SessionKey('$A', '$B' + '$A', k)` at position 34,
`K(k)` at position 37; no `LtkReveal` on the trace, and its one `EphkReveal` at position 35. -/
theorem Session_Key_Secrecy_PFS_refuted : ¬ Session_Key_Secrecy_PFS := by
  intro h
  have hf := h Witness.s11 Witness.reachable Witness.linear restrictions_hold
    ((.pub "$A" : GTerm).eval sig)
    ((.pub "$B" : GTerm).eval sig) (GTerm.isNormal_eval sig (.pub "$B") (by native_decide))
    ((.pub "$A" : GTerm).eval sig) (GTerm.isNormal_eval sig (.pub "$A") (by native_decide))
    ((.app "exp" [.app "em" [.pub "P", .pub "P"],
      .app "mult" [.fresh 5, .app "mult" [.fresh 20, .fresh 27]]] : GTerm).eval sig) 34 37
    ⟨(actionAt_iff _ _ _).2 (by native_decide), (actionAt_iff _ _ _).2 (by native_decide)⟩
  have hall : (actionsOf (A := Action) Witness.s11).all (fun p => match p.2 with
      | .user (.LtkReveal _) => false
      | .user (.EphkReveal _) => decide (34 < p.1)
      | _ => true) = true := by native_decide
  have hno : ∀ l a, ActionAt Witness.s11 l (LAction.user a) →
      (∀ x, a ≠ Action.LtkReveal x) ∧ (∀ x, a = Action.EphkReveal x → 34 < l) := by
    intro l a hl
    have := List.all_eq_true.1 hall _ ((actionAt_iff _ _ _).1 hl)
    cases a <;> simp_all
  rcases hf with ⟨l, hl, -⟩ | ⟨l, hl, -⟩ | ⟨l, hl, -⟩ | ⟨l, x, hl, hlt⟩
  · exact (hno _ _ hl).1 _ rfl
  · exact (hno _ _ hl).1 _ rfl
  · exact (hno _ _ hl).1 _ rfl
  · have := (hno _ _ hl).2 x rfl
    omega

end Joux_EphkRev
