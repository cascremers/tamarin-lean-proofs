/-
  Design document §14 item 38 (D204): `Login_reachable` of
  `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` (and its identical copy in
  `fast/`), the copy whose multiset union is the user-defined AC symbol `add`, on the replay's trace (the
  replay's witness, `.corpus/…/Yubikey_multiset.replay.Login_reachable.lean`): as for the original
  (`Distribution/examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset/YubikeyMultisetReplayProofs.lean`), the restriction `smaller` needs the witness
  `z = '1'` of `Smaller('1', add('1', '1'))`. The original's description follows.
-/
/-
  Design document §16 (D70): `Login_reachable` of
  `examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset.spthy`, an exists-trace lemma that
  Tamarin verifies, on the trace of the replay (design document §14, item 25). The replay cannot
  prove it: the restriction `smaller` (`Smaller(a, b) ==> Ex z. a + z = b`) needs a witness `z`
  modulo AC, which `TamarinDyLean.ev` does not search. On the trace, the one `Smaller` action is
  `Smaller('1', '1' + '1')`, with `z = '1'`.
-/
import Distribution.examples.csf26_ac.Shared.ACYubikeyMultiset
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace YubikeyMultisets

namespace Witness

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "1") _ (by native_decide))
def i3 : transition.Input := ⟨.isend, (.app "add" [.pub "1", .pub "1"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "add" [.pub "1", .pub "1"]) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : BuyANewYubikey.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (trivial)
def i5 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ pid := (.fresh 7 : GTerm).eval sig, sc := (.pub "1" : GTerm).eval sig } : Yubikey_Plugin.Vars), [11, 3])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.fresh 7) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide)⟩)
def i6 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ pid := (.fresh 7 : GTerm).eval sig, sid := (.fresh 8 : GTerm).eval sig, tc := (.app "add" [.pub "1", .pub "1"] : GTerm).eval sig, k := (.fresh 6 : GTerm).eval sig } : Yubikey_PressButton.Vars), [10, 16, 13, 5])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.fresh 7) (by native_decide), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), GTerm.isNormal_eval sig (.app "add" [.pub "1", .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.fresh 6) (by native_decide)⟩)
def i7 : transition.Input := ⟨.isend, (.app "pair" [.fresh 7, .app "pair" [.pub "?nonce", .app "senc" [.app "pair" [.fresh 8, .app "pair" [.app "add" [.pub "1", .pub "1"], .fresh 17]], .fresh 6]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.sent 14, .app "pair" [.pub "?nonce", .app "snd" [.app "snd" [.sent 21]]]]) _ (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ pid := (.fresh 7 : GTerm).eval sig, sid := (.fresh 8 : GTerm).eval sig, otc := (.pub "1" : GTerm).eval sig, nonce := (.pub "?nonce" : GTerm).eval sig, tc := (.app "add" [.pub "1", .pub "1"] : GTerm).eval sig, pr := (.fresh 17 : GTerm).eval sig, k := (.fresh 6 : GTerm).eval sig } : Server_ReceiveOTP_NewSession.Vars), [12, 23, 13, 1])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨GTerm.isNormal_eval sig (.fresh 7) (by native_decide), GTerm.isNormal_eval sig (.fresh 8) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide), GTerm.isNormal_eval sig (.pub "?nonce") (by native_decide), GTerm.isNormal_eval sig (.app "add" [.pub "1", .pub "1"]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 17 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 6) (by native_decide)⟩)

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear Action s8 := linear_of_nodup s8 (by native_decide)

end Witness

/-- The restriction on the replayed trace: `z = '1'` for its `Smaller` action. -/
theorem restrictions_hold : Restrictions Witness.s8 := by
  refine ⟨fun i a _ b hi => ?_, trivial⟩
  rw [actionAt_iff] at hi
  have hall : (actionsOf (A := Action) Witness.s8).all (fun p => match p.2 with
      | .user (.Smaller a b) => decide (app sig "add" [a, (.pub "1" : GTerm).eval sig] = b)
      | _ => true) = true := by native_decide
  have := List.all_eq_true.1 hall _ hi
  simp only [decide_eq_true_eq] at this
  exact ⟨_, GTerm.isNormal_eval sig (.pub "1") (by native_decide), this⟩

theorem Login_reachable_proof : Login_reachable := by
  refine ⟨Witness.s8, Witness.reachable, Witness.linear, restrictions_hold, ?_⟩
  have h : (actionsOf (A := Action) Witness.s8).any (fun p => match p.2 with
      | .user (.Login ..) => true
      | _ => false) = true := by native_decide
  obtain ⟨⟨i, a⟩, hm, ha⟩ := List.any_eq_true.1 h
  rcases a with m | a
  · simp at ha
  · cases a <;> simp at ha <;> exact ⟨i, _, _, _, _, (actionAt_iff _ _ _).2 hm⟩

end YubikeyMultisets
