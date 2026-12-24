/-
  Design document §14 item 38 (D204): `Session_Key_Secrecy_PFS` of
  `examples/csf26-ac/multiset-UD/bilinear/Joux_EphkRev.spthy` (and its identical copy in `fast/`), the copy
  whose multiset union is the user-defined AC symbol `add`, an all-traces lemma that Tamarin falsifies,
  refuted on the trace of the replay (`.corpus/…/Joux_EphkRev.replay.Session_Key_Secrecy_PFS.lean`), as the
  original (`Distribution/examples/ake/bilinear/Joux_EphkRev/Proofs.lean`): the formula binds `B` and `C` in
  `SessionKey(A, add(B, C), sessKey)` below the AC symbol, which `TamarinDyLean.ev` does not pin, so they are
  given by hand. The original's description follows.
-/
/-
  Design document §16 (D70): `Session_Key_Secrecy_PFS` of `examples/ake/bilinear/Joux_EphkRev.spthy`,
  an all-traces lemma that Tamarin falsifies, refuted on the trace of the replay (design document
  §14, items 25 and 33). The replay finds Tamarin's attack but cannot prove `¬ L`: the formula
  binds `B` and `C` in `SessionKey(A, B + C, sessKey)` below the multiset union, which
  `TamarinDyLean.ev` does not pin. Here they are given by hand.

  The attack (16 steps in Tamarin): `$A` registers twice (two long-term keys) and runs `Proto1`
  twice, with ephemeral keys `~ekA` and `~ekC`; `$B` runs `Proto1` with `~ekB`. The first session of
  `$A` runs `Proto2` with `B = '$B'` and `C = '$A'` (its own second session) and logs
  `SessionKey('$A', '$B' + '$A', em('P','P')^(~ekA*~ekB*~ekC))`. After that, the attacker reveals
  `~ekC` (`EphkReveal`) and computes the key as `em(pmult(~ekA,'P'), pmult(~ekB,'P'))^~ekC`. No
  long-term key is revealed, and the only `EphkReveal` comes after the `SessionKey` action, so no
  disjunct of the conclusion holds.
-/
import Distribution.examples.csf26_ac.Shared.ACJouxEphkRev
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Joux_EphkRev

/- The trace of the replay (`.corpus/examples/ake/bilinear/Joux_EphkRev.replay.Session_Key_Secrecy_PFS.lean`). -/
namespace Witness

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, ltkA := (.fresh 0 : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, C := (.pub "$C" : GTerm).eval sig } : Proto1.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 0) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true)⟩)
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$C" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig } : Register_pk.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$C" : GTerm).eval sig, ltkA := (.fresh 10 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, C := (.pub "$B" : GTerm).eval sig } : Proto1.Vars), [12])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨(by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig, ltkA := (.fresh 15 : GTerm).eval sig, B := (.pub "$A" : GTerm).eval sig, C := (.pub "$C" : GTerm).eval sig } : Proto1.Vars), [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨(by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 15) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true)⟩)
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 25, .pub "P"], .app "sign" [.app "pair" [.pub "$B", .app "pair" [.app "add" [.pub "$A", .pub "$C"], .app "pmult" [.fresh 25, .pub "P"]]], .fresh 15]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "fst" [.sent 29], .app "snd" [.sent 29]]) _ (by native_decide))
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 20, .pub "P"], .app "sign" [.app "pair" [.pub "$C", .app "pair" [.app "add" [.pub "$A", .pub "$B"], .app "pmult" [.fresh 20, .pub "P"]]], .fresh 10]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 24], .app "snd" [.sent 24]]) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$C" : GTerm).eval sig, C := (.pub "$B" : GTerm).eval sig, ekA := (.fresh 5 : GTerm).eval sig, ltkB := (.fresh 10 : GTerm).eval sig, ltkC := (.fresh 15 : GTerm).eval sig, XB := (.app "pmult" [.fresh 20, .pub "P"] : GTerm).eval sig, XC := (.app "pmult" [.fresh 25, .pub "P"] : GTerm).eval sig } : Proto2.Vars), [7, 13, 18, 33, 31])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$C" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 5 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), GTerm.isNormal_eval sig (.fresh 15) (by native_decide), GTerm.isNormal_eval sig (.app "pmult" [.fresh 20, .pub "P"]) (by native_decide), GTerm.isNormal_eval sig (.app "pmult" [.fresh 25, .pub "P"]) (by native_decide)⟩)
def i10 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.fresh 5 : GTerm).eval sig } : EphkRev.Vars), [8])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (GTerm.isNormal_eval sig (.fresh 5) (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.fresh 25 : GTerm).eval sig } : EphkRev.Vars), [28])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (GTerm.isNormal_eval sig (.fresh 25) (by native_decide))
def i12 : transition.Input := ⟨.isend, (.app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 5, .app "mult" [.fresh 20, .fresh 25]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "exp" [.app "em" [.app "fst" [.sent 24], .pub "P"], .app "mult" [.sent 36, .sent 38]]) _ (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear Action s12 := linear_of_nodup s12 (by native_decide)

end Witness

/-- The theory has no restrictions. -/
theorem restrictions_hold : Restrictions Witness.s12 :=
  Restrictions.of_eval Witness.s12 (by native_decide)

/-- `B = '$B'` and `C = '$C'` for the action `SessionKey('$A', add('$B', '$C'), k)` at position 34,
`K(k)` at position 39; no `LtkReveal` on the trace, and its two `EphkReveal`s at positions 35 and 37
(the replay's trace of the copy: `$A`'s session with `$B` and `$C`, after which the attacker reveals
two ephemeral keys). -/
theorem Session_Key_Secrecy_PFS_refuted : ¬ Session_Key_Secrecy_PFS := by
  intro h
  have hf := h Witness.s12 Witness.reachable Witness.linear restrictions_hold
    ((.pub "$A" : GTerm).eval sig)
    ((.pub "$B" : GTerm).eval sig) (GTerm.isNormal_eval sig (.pub "$B") (by native_decide))
    ((.pub "$C" : GTerm).eval sig) (GTerm.isNormal_eval sig (.pub "$C") (by native_decide))
    ((.app "exp" [.app "em" [.pub "P", .pub "P"],
      .app "mult" [.fresh 5, .app "mult" [.fresh 20, .fresh 25]]] : GTerm).eval sig) 34 39
    ⟨(actionAt_iff _ _ _).2 (by native_decide), (actionAt_iff _ _ _).2 (by native_decide)⟩
  have hall : (actionsOf (A := Action) Witness.s12).all (fun p => match p.2 with
      | .user (.LtkReveal _) => false
      | .user (.EphkReveal _) => decide (34 < p.1)
      | _ => true) = true := by native_decide
  have hno : ∀ l a, ActionAt Witness.s12 l (LAction.user a) →
      (∀ x, a ≠ Action.LtkReveal x) ∧ (∀ x, a = Action.EphkReveal x → 34 < l) := by
    intro l a hl
    have := List.all_eq_true.1 hall _ ((actionAt_iff _ _ _).1 hl)
    cases a <;> simp_all
  rcases hf with ((⟨l, hl, -⟩ | ⟨l, hl, -⟩) | ⟨l, hl, -⟩) | ⟨l, x, hl, hlt⟩
  · exact (hno _ _ hl).1 _ rfl
  · exact (hno _ _ hl).1 _ rfl
  · exact (hno _ _ hl).1 _ rfl
  · have := (hno _ _ hl).2 x rfl
    omega

end Joux_EphkRev
