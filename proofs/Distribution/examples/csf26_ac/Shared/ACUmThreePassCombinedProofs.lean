/-
  Design document §14 item 38 (D204): the counterexample to `CK_secure_UM3` of
  `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined.spthy` (and its identical copy in `fast/`), the
  copy whose multiset union is the user-defined AC symbol `add`, on the trace of the replay
  (`.corpus/…/UM_three_pass_combined.replay.CK_secure_UM3.lean`), as for the original
  (`Distribution/examples/ake/dh/UM_three_pass_combined/Proofs.lean`). The printed rule `I_Complete` has no `let`s, so the
  session identifier and key are written out (`sidC`, `keyC`). The original's description follows.
-/
/-
  Design document §16 (D70): the counterexample to `CK_secure_UM3` of
  `examples/ake/dh/UM_three_pass_combined.spthy`, an all-traces lemma that Tamarin falsifies, on the
  trace of the replay (design document §14, items 25 and 26). The replay cannot refute it: its
  formula contains `Ex rest. matchingComm + rest = comm`, a pattern modulo AC that
  `TamarinDyLean.ev` does not decide. The refutation does not need it: on the trace, `$A` completes
  a session `s = <'UM3', $A, $B, comm>` whose key the attacker knows; the trace has no
  `SessionKeyReveal(s)` (the one reveal is of the one-pass session of `$B`), no `Corrupt` and no
  `SessionStateReveal`, and every `Sid` names `$A` first, so no matching session
  `<'UM3', $B, $A, _>` exists.
-/
import Distribution.examples.csf26_ac.Shared.ACUmThreePassCombined
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace UM_three_pass_combined

/-- A pair is a node (no equation has `pair` at its root; as `app_free`). -/
theorem pair_app (args : List Bytes) : app sig "pair" args = node "pair" args := by
  unfold Tamarin.app
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have : sig.rules.findSome? (fun r => r.rewrite? "pair" args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? "pair" args with
    | none => rfl
    | some b => exact absurd (List.mem_filterMap.2 ⟨r, hr, Semantics.RRule.root?_of_rewrite hrw⟩) (by decide)
  rw [this]
  rfl

namespace Witness

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig } : I_Activate.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (⟨(by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true)⟩)
def i2 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 0] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 4) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$A" : GTerm).eval sig } : Register_key_honest.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 ((by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true))
def i4 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ A := (.pub "$B" : GTerm).eval sig } : Register_key_honest.Vars), [])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 ((by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true))
def i5 : transition.Input := ⟨.rule ⟨10, by decide⟩, (({ X := (.app "exp" [.pub "g", .fresh 0] : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, eb := (.fresh 12 : GTerm).eval sig, A := (.pub "$A" : GTerm).eval sig, ea := (.fresh 7 : GTerm).eval sig } : UM1_R_Complete.Vars), [6, 14, 10])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (⟨GTerm.isNormal_eval sig (.app "exp" [.pub "g", .fresh 0]) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 12 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 7 : GTerm).eval sig) = true)⟩)
def i6 : transition.Input := ⟨.rule ⟨16, by decide⟩, (({ sid := (.app "pair" [.pub "$B", .app "pair" [.pub "$A", .app "exp" [.pub "g", .fresh 0]]] : GTerm).eval sig, A := (.pub "$B" : GTerm).eval sig, k := (.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]] : GTerm).eval sig } : Reveal_SessionKey.Vars), [19])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨GTerm.isNormal_eval sig (.app "pair" [.pub "$B", .app "pair" [.pub "$A", .app "exp" [.pub "g", .fresh 0]]]) (by native_decide), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]]) (by native_decide)⟩)
def i7 : transition.Input := ⟨.isend, (.app "second" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "second" [.sent 21]) _ (by native_decide))
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "exp" [.pub "g", .fresh 12], .app "MAC" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]]], .app "pair" [.pub "I", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.sent 16, .app "MAC" [.app "first" [.sent 21], .app "pair" [.pub "I", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.sent 4, .sent 16]]]]]]) _ (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ ex := (.fresh 0 : GTerm).eval sig, A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, Y := (.app "exp" [.pub "g", .fresh 12] : GTerm).eval sig, eb := (.fresh 12 : GTerm).eval sig, ea := (.fresh 7 : GTerm).eval sig } : I_Complete.Vars), [2, 25, 9, 15])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (⟨(by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$A" : GTerm).eval sig) = true), (by native_decide : Tamarin.isPub ((.pub "$B" : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "exp" [.pub "g", .fresh 12]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 12 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 7 : GTerm).eval sig) = true)⟩)

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear Action s9 := linear_of_nodup s9 (by native_decide)

end Witness

open Witness

/-- The values of the replay's `I_Complete` step. -/
def σC : I_Complete.Vars :=
  ({ ex := (.fresh 0 : GTerm).eval sig, A := (.pub "$A" : GTerm).eval sig, B := (.pub "$B" : GTerm).eval sig, Y := (.app "exp" [.pub "g", .fresh 12] : GTerm).eval sig, eb := (.fresh 12 : GTerm).eval sig, ea := (.fresh 7 : GTerm).eval sig } : I_Complete.Vars)

/-- `X = g^~ex`, `kstring`, `key`, `conf`, `confB` and `sid` of `I_Complete` (the original's `let`s; the
    printed rule writes them out). -/
def gX : Bytes := (pub "g") ^ₜ σC.ex
def kstring : Bytes := h(⟪σC.Y ^ₜ σC.ex, ((pub "g") ^ₜ σC.eb) ^ₜ σC.ea, σC.A, σC.B, gX, σC.Y⟫)
def keyC : Bytes := second(kstring)
def confC : Bytes := MAC(first(kstring), ⟪(pub "R"), σC.B, σC.A, σC.Y, gX⟫)
def confBC : Bytes := MAC(first(kstring), ⟪(pub "I"), σC.A, σC.B, gX, σC.Y⟫)
def commC : Bytes := add(⟪(pub "1"), gX⟫, ⟪(pub "2"), σC.Y, confBC⟫, ⟪(pub "3"), confC⟫)
def sidC : Bytes := ⟪pub "UM3", σC.A, σC.B, commC⟫

/-- `<'UM3', a, b, c> = <'UM3', a', b', c'>` gives `a = a'` and `b = b'`. -/
theorem sid_inj {a b c a' b' c' : Bytes} (h : ⟪pub "UM3", a, b, c⟫ = ⟪pub "UM3", a', b', c'⟫) : a = a' ∧ b = b' := by
  simp only [tuple, pair_app] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at h1
  have h2 := (node_inj h1).2
  simp only [List.cons.injEq, and_true] at h2
  obtain ⟨rfl, h3⟩ := h2
  have h4 := (node_inj h3).2
  simp only [List.cons.injEq, and_true] at h4
  exact ⟨rfl, h4.1⟩

/-- The `X = g^~ex` of the session. -/
def gx0 : Bytes := (.app "exp" [.pub "g", .fresh 0] : GTerm).eval sig

/-- The trace's `Sid` actions name `$A` first: the completed session's and the activated one's. -/
theorem sid_of {l : Nat} {x : Bytes} (h : ActionAt s9 l (LAction.user (Action.Sid x))) :
    x = sidC ∨ x = ⟪pub "UM3", σC.A, σC.B, gx0⟫ := by
  rw [actionAt_iff] at h
  have hall : (actionsOf (A := Action) s9).all (fun p => match p.2 with
      | .user (.Sid x) => decide (x = sidC ∨ x = ⟪pub "UM3", σC.A, σC.B, gx0⟫)
      | _ => true) = true := by native_decide
  simpa using List.all_eq_true.1 hall _ h

theorem no_skr {l : Nat} (h : ActionAt s9 l (LAction.user (Action.SessionKeyReveal (sidC)))) :
    False := by
  rw [actionAt_iff] at h
  have hall : (actionsOf (A := Action) s9).all (fun p => match p.2 with
      | .user (.SessionKeyReveal x) => decide (x ≠ sidC)
      | _ => true) = true := by native_decide
  simpa using List.all_eq_true.1 hall _ h

theorem no_corrupt {l : Nat} {X : Bytes} (h : ActionAt s9 l (LAction.user (Action.Corrupt X))) : False := by
  rw [actionAt_iff] at h
  have hall : (actionsOf (A := Action) s9).all (fun p => match p.2 with
      | .user (.Corrupt _) => false
      | _ => true) = true := by native_decide
  simpa using List.all_eq_true.1 hall _ h

theorem no_ssr {l : Nat} {X : Bytes} (h : ActionAt s9 l (LAction.user (Action.SessionStateReveal X))) : False := by
  rw [actionAt_iff] at h
  have hall : (actionsOf (A := Action) s9).all (fun p => match p.2 with
      | .user (.SessionStateReveal _) => false
      | _ => true) = true := by native_decide
  simpa using List.all_eq_true.1 hall _ h

theorem ab_ne : σC.B ≠ σC.A := by native_decide

theorem CK_secure_UM3_proof : ¬ CK_secure_UM3 := by
  intro h
  have hC : ActionAt s9 26 (LAction.user (Action.Complete (sidC) (pub "I") (keyC))) :=
    (actionAt_iff _ _ _).2 (by native_decide)
  have hK : ActionAt s9 22 (LAction.K (keyC) : LAction Action) := (actionAt_iff _ _ _).2 (by native_decide)
  rcases h s9 reachable linear (Restrictions.of_eval s9 (by native_decide)) 26 22 (pub "I") σC.A σC.B
      keyC sidC commC ⟨⟨hC, hK⟩, rfl⟩ with
    (((⟨_, h1⟩ | ⟨_, h2, -⟩) | ⟨_, h3, -⟩) | ⟨_, _, mc, -, ⟨⟨⟨h4, -⟩, -⟩, -⟩, -⟩) | ⟨-, _, h5, -⟩
  · exact no_skr h1
  · exact no_corrupt h2
  · exact no_ssr h3
  · rcases sid_of h4 with he | he <;> exact ab_ne (sid_inj he).1
  · exact no_corrupt h5

end UM_three_pass_combined
