/-
  Design document §14 item 31 (D99): `injPS` and `injSP` of
  `examples/sapic/export/SSH/ssh-without-forwarding.spthy` (SSH's key exchange and public-key user
  authentication), on Tamarin's translation of the processes (56 rules), with Bob DyLean's
  methodology, without hypotheses.

  Both lemmas are signature arguments; no Diffie-Hellman secrecy is needed:
  * the server keys `~skS` and the user keys `~skP` are secret (they are only used to sign and
    under `pk`), with the usages `uS` and `uP`; every other value is publishable (the exponents
    `~a`, `~b` are public: a power `B^a` of a publishable `B` is publishable);
  * the signature predicate (`signPredK`, which sees the key): a server key signs
    `<'server_sign', hash(<pk(skS), gA, gB>)>` only after `AcceptS(gA, gB, pk(skS), pkP)`, and a user
    key signs `hash(<pkS, gA, B>)` only after `AcceptP2(gA, B, pkS, pk(skP))`;
  * the check `if verify(sig, m, pk(k)) = true` is a restriction (`predicate_eq`), so the proof runs
    in the transition system restricted to it (`TamarinDyLean/ProtocolProofs/Restricted.lean`, D152): after the
    check, `sig = sign(m, k)`, and `sig` was received, so it is publishable and the signature
    predicate holds (the key is secret). The state after the check records the logged action.

  `injPS`: `AcceptP(gA, B, pkS, pkP)` follows P's check of the server's signature, so an
  `AcceptS(gA, B, pkS, pkP2)` was logged before. `injSP`: `AcceptS2(gA, gB, pkS, pkP)` follows S's
  check of the user's signature on `hash(<pkS, gA, gB>)`, so `AcceptP2(gA, gB, pkS, pkP)` was logged
  before. Tamarin proves them with the helper lemmas `secretP` and `secretS`, which the translation
  omits (they use `KU`, D15); the labels make them unnecessary here.
-/
import Distribution.examples.sapic.export.SSH.ssh_without_forwarding.Theory
import Distribution.examples.sapic.export.Shared.SapicBigKit
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted

/- Proof search treats `app`, the normalising constructor, as opaque (D281, design document
   §11.1 F1, §16.y): comparing two message terms never runs the normaliser. The kernel, which
   checks the proofs, is unaffected. -/
attribute [local irreducible] Tamarin.app

open DY Tamarin Tamarin.SapicBig
open Tamarin.Notation

namespace temp

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the signature predicate -/

/-- The usage of the server keys `~skS`. -/
def uS : Usage := { type := "SshServerKey", tag := "", data := none }
/-- The usage of the user keys `~skP`. -/
def uP : Usage := { type := "SshUserKey", tag := "", data := none }

theorem uS_ne_uP : uS ≠ uP := by simp [uS, uP]

/-- An action is logged in the trace. -/
def Logged (a : Action) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user a)

theorem Logged.later {a : Action} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : Logged a tr1) : Logged a tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- A server key signs `<'server_sign', hash(<pk(k), gA, gB>)>` after `AcceptS(gA, gB, pk(k), pkP)`; a
    user key signs `hash(<pkS, gA, B>)` after `AcceptP2(gA, B, pkS, pk(k))`. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k u m tr :=
    (u = uS → ∃ gA gB pkP, m = ⟪pub "server_sign", hash(⟪pk(k), gA, gB⟫)⟫ ∧
        Logged (Action.AcceptS gA gB pk(k) pkP) tr.erase) ∧
    (u = uP → ∃ pkS gA gB, m = hash(⟪pkS, gA, gB⟫) ∧ Logged (Action.AcceptP2 gA gB pkS pk(k)) tr.erase)
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    have he := Trace.erase.mono _ _ hle
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨a, b, c, hm, hl⟩ := h.1 hu; exact ⟨a, b, c, hm, hl.later he⟩
    · obtain ⟨a, b, c, hm, hl⟩ := h.2 hu; exact ⟨a, b, c, hm, hl.later he⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A server key `~skS`: secret, with the usage `uS`. -/
structure KS (k : Bytes) (tr : ProofTrace) : Prop where
  inv : k.Invariant tr
  lab : k.label tr = Label.secret
  use : k.HasUsage uS tr

/-- A user key `~skP`: secret, with the usage `uP`. -/
structure KP (k : Bytes) (tr : ProofTrace) : Prop where
  inv : k.Invariant tr
  lab : k.label tr = Label.secret
  use : k.HasUsage uP tr

theorem KS.later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : KS k tr1) : KS k tr2 :=
  let ⟨a, b, c⟩ := lift3 hle ⟨h.1, h.2, h.3⟩; ⟨a, b, c⟩
theorem KP.later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : KP k tr1) : KP k tr2 :=
  let ⟨a, b, c⟩ := lift3 hle ⟨h.1, h.2, h.3⟩; ⟨a, b, c⟩
theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h

theorem KS.ofFresh {k : Bytes} {tr : ProofTrace}
    (h : k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage uS tr) : KS k tr := ⟨h.1, h.2.1, h.2.2⟩
theorem KP.ofFresh {k : Bytes} {tr : ProofTrace}
    (h : k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage uP tr) : KP k tr := ⟨h.1, h.2.1, h.2.2⟩
theorem pub_of_fresh {x : Bytes} {tr : ProofTrace} {u : Usage}
    (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage u tr) : x.Publishable tr :=
  ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem KS.usage {k : Bytes} {tr : ProofTrace} (h : KS k tr) : k.usage tr = uS := by
  rcases h.use with hu | hu
  · exact hu
  · rw [h.lab] at hu; exact (secret_not_pub hu).elim
theorem KP.usage {k : Bytes} {tr : ProofTrace} (h : KP k tr) : k.usage tr = uP := by
  rcases h.use with hu | hu
  · exact hu
  · rw [h.lab] at hu; exact (secret_not_pub hu).elim
theorem KS.not_pub {k : Bytes} {tr : ProofTrace} (h : KS k tr) : ¬ k.Publishable tr := fun hp => by
  have := hp.2; rw [h.lab] at this; exact secret_not_pub this
theorem KP.not_pub {k : Bytes} {tr : ProofTrace} (h : KP k tr) : ¬ k.Publishable tr := fun hp => by
  have := hp.2; rw [h.lab] at this; exact secret_not_pub this

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 v_skS_1 => KS v_skS_1 tr
    | .State_111 v_skS_1 => KS v_skS_1 tr
    | .Semistate_1111 v_skS_1 => KS v_skS_1 tr
    | .State_1111 v_skS_1 => KS v_skS_1 tr
    | .State_11111 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_111111 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .Semistate_1111111 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_1111111 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_11111111 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_11111112 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_111111111 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_1111111111 v_a_1 v_skP_1 v_skS_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_11111111111 v_a_1 v_skP_1 v_skS_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_1111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_1111111111112 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_11111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ (∃ pkP2, Logged (Action.AcceptS (pub "g" ^ₜ v_a_1) v_B_1 pk(v_skS_1) pkP2) tr.erase)
    | .State_11111111111112 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_1111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_11111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_111111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_1111111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_1111111111111111112 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_11111111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr ∧ Logged (Action.AcceptP2 (pub "g" ^ₜ v_a_1) v_B_1 pk(v_skS_1) pk(v_skP_1)) tr.erase
    | .State_111111111111111111111 v_a_1 v_skP_1 v_skS_1 v_B_1 v_opks_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_opks_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_111111121 v_skP_1 v_skS_1 => KP v_skP_1 tr ∧ KS v_skS_1 tr
    | .State_1111111211 v_skP_1 v_skS_1 v_gA_2 => KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_gA_2.Publishable tr
    | .State_11111112111 v_b_1 v_skP_1 v_skS_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_gA_2.Publishable tr
    | .State_111111121111 v_b_1 v_skP_1 v_skS_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_gA_2.Publishable tr ∧ Logged (Action.AcceptS v_gA_2 (pub "g" ^ₜ v_b_1) pk(v_skS_1) pk(v_skP_1)) tr.erase
    | .State_1111111211111 v_b_1 v_skP_1 v_skS_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_gA_2.Publishable tr
    | .State_11111112111111 v_b_1 v_skP_1 v_skS_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_111111121111111 t0 v_b_1 v_skP_1 v_skS_1 v_userauth_1 v_gA_2 => t0.Publishable tr ∧ v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_1111111211111101 v_x_3 v_b_1 v_skP_1 v_skS_1 v_userauth_1 v_gA_2 => v_x_3.Publishable tr ∧ v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_111111121111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_1111111211111111 v_mess_1 v_b_1 v_skP_1 v_skS_1 v_mess_1_2 v_userauth_1 v_gA_2 => v_mess_1.Publishable tr ∧ v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1_2.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_11111112111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_111111121111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_1111111211111111111 t0 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_signans_1 v_userauth_1 v_gA_2 => t0.Publishable tr ∧ v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_11111112111111111101 v_x_3 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_signans_1 v_userauth_1 v_gA_2 => v_x_3.Publishable tr ∧ v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_11111112111111111111 v_mess2_1 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1_2 v_signans_1 v_userauth_1 v_gA_2 => v_mess2_1.Publishable tr ∧ v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1_2.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_11111112111111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1 v_sig2_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1.Publishable tr ∧ v_sig2_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_111111121111111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1 v_sig2_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1.Publishable tr ∧ v_sig2_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr ∧ Logged (Action.AcceptP2 v_gA_2 (pub "g" ^ₜ v_b_1) pk(v_skS_1) pk(v_skP_1)) tr.erase
    | .State_111111121111111111112 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1 v_sig2_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1.Publishable tr ∧ v_sig2_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211111111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1 v_sig2_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1.Publishable tr ∧ v_sig2_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_11111112111111111111111 v_b_1 v_skP_1 v_skS_1 v_mess_1 v_mess2_1 v_sig2_1 v_signans_1 v_userauth_1 v_gA_2 => v_b_1.Publishable tr ∧ KP v_skP_1 tr ∧ KS v_skS_1 tr ∧ v_mess_1.Publishable tr ∧ v_mess2_1.Publishable tr ∧ v_sig2_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_gA_2.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f <;> split_hyps <;> split_conj <;>
      first
      | exact pub_later hle (by with_reducible assumption)
      | exact KS.later hle (by with_reducible assumption)
      | exact KP.later hle (by with_reducible assumption)
      | exact Logged.later he (by with_reducible assumption)
      | exact ⟨_, Logged.later he (by with_reducible assumption)⟩

/-- `AcceptP(gA, B, pkS, pkP)`: an `AcceptS(gA, B, pkS, pkP2)` is logged before; `AcceptS2(gA, gB, pkS,
    pkP)`: an `AcceptP2(gA, gB, pkS, pkP)` is logged before. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AcceptP gA gB pkS _ => ∃ pkP2, Logged (Action.AcceptS gA gB pkS pkP2) tr.erase
    | .AcceptS2 gA gB pkS pkP => Logged (Action.AcceptP2 gA gB pkS pkP) tr.erase
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

#tamarin_rule_kit

/-! ## Messages -/

/-- What the attacker decrypts: the message of a publishable `<senc(x, k), k>`. -/
theorem sdec_pub {x k : Bytes} {tr : ProofTrace} (h : (⟪senc(x, k), k⟫).Publishable tr) : x.Publishable tr := by
  have hs := tuple_args_publishable sig_known rfl h (by simp) (senc(x, k)) (by simp)
  rw [Sym.senc] at hs
  obtain ⟨hxi, hk⟩ := senc_inv hs
  rcases hk with ⟨-, hf⟩ | ⟨hx, -⟩
  · exact hf.elim
  · exact hx

theorem tuple3_pub {a b c : Bytes} {tr : ProofTrace} (h : (⟪a, b, c⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
   tuple_args_publishable sig_known rfl h (by simp) b (by simp),
   tuple_args_publishable sig_known rfl h (by simp) c (by simp)⟩

theorem tuple2_pub {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
   tuple_args_publishable sig_known rfl h (by simp) b (by simp)⟩

/-- A public key is publishable. -/
theorem pkPub {k : Bytes} {tr : ProofTrace} (h : k.Invariant tr) : (pk(k)).Publishable tr := by
  rw [Sym.pk]; exact pk_publishable h

/-- `app_publishable` with the default public powers. -/
theorem appPub {f : String} {args : List Bytes} {tr : ProofTrace} (hpriv : f ∈ reserved ∨ AppRoles.priv f = false)
    (h : ∀ a ∈ args, a.Publishable tr) : (app sig f args).Publishable tr :=
  app_publishable sig_known f args h hpriv (Or.inr (dhDropAt_default (fun _ => rfl) tr))

/-! ## The restricted transition system -/

/-- The steps keep the restriction `predicate_eq`. -/
abbrev P : ExecTrace → Prop := predicate_eq

theorem P_closed : PrefixClosed P := fun _ _ hle h i a b hi => h i a b (actionAt_later hle hi)

/-- A check `verify(s, m, pk(k)) = true` that passed: `s = sign(m, k)`. -/
theorem verify_true {s m k : Bytes} (h : verify(s, m, pk(k)) = true()) : s = node "sign" [m, k] := by
  rw [Sym.pk] at h
  rcases app_verify sig_known rfl s m (node "pk" [k]) with ⟨k', hs, hp, -⟩ | hn
  · have := (node_inj hp).2
    simp only [List.cons.injEq, and_true] at this
    subst this; exact hs
  · rw [hn, Sym.true] at h; exact absurd (node_inj h).1 (by decide)

/-- A publishable signature with a server key: the signature predicate of `uS`. -/
theorem sigS_of_pub {m k : Bytes} {tr : ProofTrace} (hk : KS k tr) (hs : (node "sign" [m, k]).Publishable tr) :
    ∃ gA gB pkP, m = ⟪pub "server_sign", hash(⟪pk(k), gA, gB⟫)⟫ ∧ Logged (Action.AcceptS gA gB pk(k) pkP) tr.erase := by
  rcases sign_inv hs with hp | hp
  · exact hp.1 hk.usage
  · exact (hk.not_pub hp).elim

/-- A publishable signature with a user key: the signature predicate of `uP`. -/
theorem sigP_of_pub {m k : Bytes} {tr : ProofTrace} (hk : KP k tr) (hs : (node "sign" [m, k]).Publishable tr) :
    ∃ pkS gA gB, m = hash(⟪pkS, gA, gB⟫) ∧ Logged (Action.AcceptP2 gA gB pkS pk(k)) tr.erase := by
  rcases sign_inv hs with hp | hp
  · exact hp.2 hk.usage
  · exact (hk.not_pub hp).elim

/-- `<a, b, c> = <a', b', c'>` gives equal components. -/
theorem tuple3_inj {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) : a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-! ## The rules keep the invariant -/

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

set_option hygiene false in
/-- A publishable message, built from publishable values, keys under `pk`, public names, and the
    honest signatures whose action is logged. -/
syntax "pubt" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pubt) => `(tactic| first
      | with_reducible assumption
      | exact pub_publishable _ _
      | (guard_arg_head Tamarin.tuple
         refine tuple_pub (by simp) ?_
         simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         split_conj <;> pubt)
      | (guard_arg_head Tamarin.app
         first
         | exact pkPub (KS.inv (by with_reducible assumption))
         | exact pkPub (KP.inv (by with_reducible assumption))
         | (refine appPub ?_ ?_
            · first | exact Or.inl (by decide) | exact Or.inr rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              split_conj <;> pubt)))

/-- An honest server signature, after its `AcceptS`. -/
theorem signS_pub {k gA gB pkP : Bytes} {tr : ProofTrace} (hk : KS k tr)
    (hl : Logged (Action.AcceptS gA gB pk(k) pkP) tr.erase) (hgA : gA.Publishable tr) (hgB : gB.Publishable tr) :
    (sign(⟪pub "server_sign", hash(⟪pk(k), gA, gB⟫)⟫, k)).Publishable tr := by
  have hm : (⟪pub "server_sign", hash(⟪pk(k), gA, gB⟫)⟫).Publishable tr := by pubt
  rw [Sym.sign]
  exact sign_publishable hm.1 hk.inv
    (.inl ⟨fun _ => ⟨gA, gB, pkP, rfl, hl⟩, fun hu => absurd (hk.usage.symm.trans hu) uS_ne_uP⟩)

/-- An honest user signature, after its `AcceptP2`. -/
theorem signP_pub {k pkS gA gB : Bytes} {tr : ProofTrace} (hk : KP k tr)
    (hl : Logged (Action.AcceptP2 gA gB pkS pk(k)) tr.erase) (hpk : pkS.Publishable tr)
    (hgA : gA.Publishable tr) (hgB : gB.Publishable tr) :
    (sign(hash(⟪pkS, gA, gB⟫), k)).Publishable tr := by
  have hm : (hash(⟪pkS, gA, gB⟫)).Publishable tr := by pubt
  rw [Sym.sign]
  exact sign_publishable hm.1 hk.inv
    (.inl ⟨fun hu => absurd (hk.usage.symm.trans hu) (Ne.symm uS_ne_uP), fun _ => ⟨pkS, gA, gB, rfl, hl⟩⟩)

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace before the step. -/
syntax "atom_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| atom_tac) => `(tactic| first
      | with_reducible assumption
      | exact pub_of_fresh hf0
      | exact KS.ofFresh hf0
      | exact KP.ofFresh hf0
      | exact sdec_pub (by with_reducible assumption)
      | exact (tuple3_pub (by with_reducible assumption)).1
      | exact (tuple3_pub (by with_reducible assumption)).2.1
      | exact (tuple3_pub (by with_reducible assumption)).2.2
      | exact (tuple2_pub (by with_reducible assumption)).1
      | exact (tuple2_pub (by with_reducible assumption)).2
      | pubt)

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace `tr'` after the step: from the trace before,
    or the step's own action. -/
macro "conc_atom " r:ident : tactic => `(tactic| first
  | exact pub_later hle (by atom_tac)
  | exact KS.later hle (by atom_tac)
  | exact KP.later hle (by atom_tac)
  | exact Logged.later (Trace.erase.mono _ _ hle) (by with_reducible assumption)
  | exact ⟨_, Logged.later (Trace.erase.mono _ _ hle) (by with_reducible assumption)⟩
  | exact ⟨_, actionAt_of_loggedAt hlog (by simp [$r:ident]; done)⟩)

set_option hygiene false in
/-- The premises of a rule obligation (`RuleInvR`), split into their atoms. -/
macro "sapic_pre " r:ident : tactic => `(tactic| (
  intro σ hs fr tr hwf hinv hfr hpos hlen hprems hst hex
  simp only [$r:ident, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const,
    implies_true, and_true, Prem.fact, stateInv_user, stateInv_In] at hprems
  split_hyps
  try (have hf0 := hfr 0 (by decide))))

set_option hygiene false in
/-- The rest of a rule obligation after `sapic_pre`: the event invariant follows from the premises,
    and the conclusions and outputs are built from the premises' atoms and the step's actions. -/
macro "sapic_post " r:ident : tactic => `(tactic| (
  refine ⟨?_, fun tr' hle hinv' hlog hP => ⟨?_, ?_⟩⟩
  · simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv] <;>
      first | with_reducible assumption | exact ⟨_, (by with_reducible assumption)⟩
  · rule_concs $r
    all_goals (split_conj; all_goals conc_atom $r)
  · intro m hm
    simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false] at hm
    all_goals (subst hm; exact pub_later hle (by pubt))))

set_option hygiene false in
/-- A rule obligation whose event invariant follows from the premises, and whose conclusions and
    outputs are built from the premises' atoms and the step's actions. -/
macro "sapic_rule " r:ident : tactic => `(tactic| (sapic_pre $r; sapic_post $r))

/-- **S signs** `<'server_sign', hash(<pk(skS), gA, g^b>)>` after its `AcceptS`. -/
theorem outsignserversignhashpkskSgAgbskSpkskSgb_0_111111121111_ok :
    RuleInvR P outsignserversignhashpkskSgAgbskSpkskSgb_0_111111121111 (LR _) := ⟨by
  sapic_pre outsignserversignhashpkskSgAgbskSpkskSgb_0_111111121111
  have hsig := signS_pub ‹KS σ.«skS.1» tr› ‹Logged _ _› ‹σ.«gA.2».Publishable tr› (by pubt)
  sapic_post outsignserversignhashpkskSgAgbskSpkskSgb_0_111111121111⟩

/-- **P signs** `hash(<pk(skS), g^a, B>)` after its `AcceptP2`. -/
theorem outsencuseranswerhashpkskSgaBsignhashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111_ok :
    RuleInvR P outsencuseranswerhashpkskSgaBsignhashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111 (LR _) := ⟨by
  sapic_pre outsencuseranswerhashpkskSgaBsignhashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111
  have hsig := signP_pub ‹KP σ.«skP.1» tr› ‹Logged _ _› (by pubt) (by pubt) ‹σ.«B.1».Publishable tr›
  sapic_post outsencuseranswerhashpkskSgaBsignhashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111⟩

/-- **P's check of the server's signature** (`predicate_eq`): `sig = sign(<'server_sign', h>, skS)`, a
    received signature with a secret key, so `AcceptS(g^a, B, pk(skS), pkP2)` was logged. -/
theorem ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111_ok :
    RuleInvR P ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111 (LR _) := ⟨by
  sapic_pre ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111
  refine ⟨by simp [Tamarin.eventInv_mkInstance, ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111,
    Tamarin.ActInv.inv], fun tr' hle hinv' hlog hP => ⟨?_, by simp [ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111]⟩⟩
  have he := hP _ _ _ (ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111.act_0 hlog)
  have hsp := verify_true he ▸ ‹σ.«sig.1».Publishable tr›
  obtain ⟨gA, gB, pkP, hm, hl⟩ := sigS_of_pub ‹KS σ.«skS.1» tr› hsp
  have h3 := tuple_inj sig_known rfl (by simp) hm
  simp only [List.cons.injEq, and_true, true_and] at h3
  have h4 := Sym.inj_hash h3
  simp only [List.cons.injEq, and_true] at h4
  obtain ⟨-, h1, h2⟩ := tuple3_inj h4
  rule_concs ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111
  split_conj
  all_goals first
    | (rw [h1, h2]; exact ⟨pkP, hl.later (Trace.erase.mono _ _ hle)⟩)
    | conc_atom ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111⟩

/-- **S's check of the user's signature** (`predicate_eq`): `sig2 = sign(hash(<pk(skS), gA, g^b>), skP)`,
    a received signature with a secret key, so `AcceptP2(gA, g^b, pk(skS), pk(skP))` was logged. -/
theorem ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111_ok :
    RuleInvR P ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111 (LR _) := ⟨by
  sapic_pre ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111
  refine ⟨by simp [Tamarin.eventInv_mkInstance, ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111,
    Tamarin.ActInv.inv], fun tr' hle hinv' hlog hP => ⟨?_, by simp [ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111]⟩⟩
  have he := hP _ _ _ (ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111.act_0 hlog)
  have hsp := verify_true he ▸ ‹σ.«sig2.1».Publishable tr›
  obtain ⟨pkS, gA, gB, hm, hl⟩ := sigP_of_pub ‹KP σ.«skP.1» tr› hsp
  have h4 := Sym.inj_hash hm
  simp only [List.cons.injEq, and_true] at h4
  obtain ⟨h0, h1, h2⟩ := tuple3_inj h4
  rule_concs ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111
  split_conj
  all_goals first
    | (rw [h0, h1, h2]; exact hl.later (Trace.erase.mono _ _ hle))
    | conc_atom ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111⟩

theorem Init_ok : RuleInvR P Init (LR _) := ⟨by sapic_rule Init⟩
theorem p_0__ok : RuleInvR P p_0_ (LR _) := ⟨by sapic_rule p_0_⟩
theorem p_1__ok : RuleInvR P p_1_ (LR _) := ⟨by sapic_rule p_1_⟩
theorem newskS_0_1_ok : RuleInvR P newskS_0_1 (fun _ _ => (fun _ => Label.secret, fun _ => uS)) := ⟨by sapic_rule newskS_0_1⟩
theorem outpkskS_0_11_ok : RuleInvR P outpkskS_0_11 (LR _) := ⟨by sapic_rule outpkskS_0_11⟩
theorem p_0_111_ok : RuleInvR P p_0_111 (LR _) := ⟨by sapic_rule p_0_111⟩
theorem p_1_111_ok : RuleInvR P p_1_111 (LR _) := ⟨by sapic_rule p_1_111⟩
theorem newskP_0_1111_ok : RuleInvR P newskP_0_1111 (fun _ _ => (fun _ => Label.secret, fun _ => uP)) := ⟨by sapic_rule newskP_0_1111⟩
theorem outpkskP_0_11111_ok : RuleInvR P outpkskP_0_11111 (LR _) := ⟨by sapic_rule outpkskP_0_11111⟩
theorem p_0_111111_ok : RuleInvR P p_0_111111 (LR _) := ⟨by sapic_rule p_0_111111⟩
theorem p_1_111111_ok : RuleInvR P p_1_111111 (LR _) := ⟨by sapic_rule p_1_111111⟩
theorem p_0_1111111_ok : RuleInvR P p_0_1111111 (LR _) := ⟨by sapic_rule p_0_1111111⟩
theorem PpkskSskPpkskP_0_11111111_ok : RuleInvR P PpkskSskPpkskP_0_11111111 (LR _) := ⟨by sapic_rule PpkskSskPpkskP_0_11111111⟩
theorem newa_0_111111111_ok : RuleInvR P newa_0_111111111 (LR _) := ⟨by sapic_rule newa_0_111111111⟩
theorem outga_0_1111111111_ok : RuleInvR P outga_0_1111111111 (LR _) := ⟨by sapic_rule outga_0_1111111111⟩
theorem insigopksB_0_11111111111_ok : RuleInvR P insigopksB_0_11111111111 (LR _) := ⟨by sapic_rule insigopksB_0_11111111111⟩
theorem ifpkskSopks_0_111111111111_ok : RuleInvR P ifpkskSopks_0_111111111111 (LR _) := ⟨by sapic_rule ifpkskSopks_0_111111111111⟩
theorem ifpkskSopks_1_111111111111_ok : RuleInvR P ifpkskSopks_1_111111111111 (LR _) := ⟨by sapic_rule ifpkskSopks_1_111111111111⟩
theorem ifverifysigserversignhashpkskSgaBpkskStrue_1_1111111111111_ok : RuleInvR P ifverifysigserversignhashpkskSgaBpkskStrue_1_1111111111111 (LR _) := ⟨by sapic_rule ifverifysigserversignhashpkskSgaBpkskStrue_1_1111111111111⟩
theorem eventAcceptPgaBpkskSpkskP_0_11111111111111_ok : RuleInvR P eventAcceptPgaBpkskSpkskP_0_11111111111111 (LR _) := ⟨by sapic_rule eventAcceptPgaBpkskSpkskP_0_11111111111111⟩
theorem eventKeyPBa_0_111111111111111_ok : RuleInvR P eventKeyPBa_0_111111111111111 (LR _) := ⟨by sapic_rule eventKeyPBa_0_111111111111111⟩
theorem outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_1111111111111111_ok : RuleInvR P outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_1111111111111111 (LR _) := ⟨by sapic_rule outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_1111111111111111⟩
theorem inuserauthanswer_0_11111111111111111_ok : RuleInvR P inuserauthanswer_0_11111111111111111 (LR _) := ⟨by sapic_rule inuserauthanswer_0_11111111111111111⟩
theorem ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_111111111111111111_ok : RuleInvR P ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_111111111111111111 (LR _) := ⟨by sapic_rule ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_111111111111111111⟩
theorem ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_111111111111111111_ok : RuleInvR P ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_111111111111111111 (LR _) := ⟨by sapic_rule ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_111111111111111111⟩
theorem eventAcceptPgaBpkskSpkskP_0_1111111111111111111_ok : RuleInvR P eventAcceptPgaBpkskSpkskP_0_1111111111111111111 (LR _) := ⟨by sapic_rule eventAcceptPgaBpkskSpkskP_0_1111111111111111111⟩
theorem p_0_111111111111111111111_ok : RuleInvR P p_0_111111111111111111111 (LR _) := ⟨by sapic_rule p_0_111111111111111111111⟩
theorem p_0_1111111111111111112_ok : RuleInvR P p_0_1111111111111111112 (LR _) := ⟨by sapic_rule p_0_1111111111111111112⟩
theorem p_0_11111111111112_ok : RuleInvR P p_0_11111111111112 (LR _) := ⟨by sapic_rule p_0_11111111111112⟩
theorem p_0_1111111111112_ok : RuleInvR P p_0_1111111111112 (LR _) := ⟨by sapic_rule p_0_1111111111112⟩
theorem SskSpkskSpkskP_0_11111112_ok : RuleInvR P SskSpkskSpkskP_0_11111112 (LR _) := ⟨by sapic_rule SskSpkskSpkskP_0_11111112⟩
theorem ingA_0_111111121_ok : RuleInvR P ingA_0_111111121 (LR _) := ⟨by sapic_rule ingA_0_111111121⟩
theorem newb_0_1111111211_ok : RuleInvR P newb_0_1111111211 (LR _) := ⟨by sapic_rule newb_0_1111111211⟩
theorem eventAcceptSgAgbpkskSpkskP_0_11111112111_ok : RuleInvR P eventAcceptSgAgbpkskSpkskP_0_11111112111 (LR _) := ⟨by sapic_rule eventAcceptSgAgbpkskSpkskP_0_11111112111⟩
theorem inuserauth_0_1111111211111_ok : RuleInvR P inuserauth_0_1111111211111 (LR _) := ⟨by sapic_rule inuserauth_0_1111111211111⟩
theorem letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_0_11111112111111_ok : RuleInvR P letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_0_11111112111111 (LR _) := ⟨by sapic_rule letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_0_11111112111111⟩
theorem letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_1_11111112111111_ok : RuleInvR P letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_1_11111112111111 (LR _) := ⟨by sapic_rule letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_1_11111112111111⟩
theorem letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_2_11111112111111_ok : RuleInvR P letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_2_11111112111111 (LR _) := ⟨by sapic_rule letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_2_11111112111111⟩
theorem letuserauthpkskPmess_0_111111121111111_ok : RuleInvR P letuserauthpkskPmess_0_111111121111111 (LR _) := ⟨by sapic_rule letuserauthpkskPmess_0_111111121111111⟩
theorem letuserauthpkskPmess_1_111111121111111_ok : RuleInvR P letuserauthpkskPmess_1_111111121111111 (LR _) := ⟨by sapic_rule letuserauthpkskPmess_1_111111121111111⟩
theorem outsencuserauthpkokkdfStoPgAbhashpkskSgAgb_0_1111111211111111_ok : RuleInvR P outsencuserauthpkokkdfStoPgAbhashpkskSgAgb_0_1111111211111111 (LR _) := ⟨by sapic_rule outsencuserauthpkokkdfStoPgAbhashpkskSgAgb_0_1111111211111111⟩
theorem insignans_0_11111112111111111_ok : RuleInvR P insignans_0_11111112111111111 (LR _) := ⟨by sapic_rule insignans_0_11111112111111111⟩
theorem letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_0_111111121111111111_ok : RuleInvR P letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_0_111111121111111111 (LR _) := ⟨by sapic_rule letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_0_111111121111111111⟩
theorem letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_1_111111121111111111_ok : RuleInvR P letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_1_111111121111111111 (LR _) := ⟨by sapic_rule letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_1_111111121111111111⟩
theorem letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_2_111111121111111111_ok : RuleInvR P letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_2_111111121111111111 (LR _) := ⟨by sapic_rule letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_2_111111121111111111⟩
theorem letuseranswerhashpkskSgAgbsigmess_0_1111111211111111111_ok : RuleInvR P letuseranswerhashpkskSgAgbsigmess_0_1111111211111111111 (LR _) := ⟨by sapic_rule letuseranswerhashpkskSgAgbsigmess_0_1111111211111111111⟩
theorem letuseranswerhashpkskSgAgbsigmess_1_1111111211111111111_ok : RuleInvR P letuseranswerhashpkskSgAgbsigmess_1_1111111211111111111 (LR _) := ⟨by sapic_rule letuseranswerhashpkskSgAgbsigmess_1_1111111211111111111⟩
theorem ifverifysighashpkskSgAgbpkskPtrue_1_11111112111111111111_ok : RuleInvR P ifverifysighashpkskSgAgbpkskPtrue_1_11111112111111111111 (LR _) := ⟨by sapic_rule ifverifysighashpkskSgAgbpkskPtrue_1_11111112111111111111⟩
theorem eventAcceptSgAgbpkskSpkskP_0_111111121111111111111_ok : RuleInvR P eventAcceptSgAgbpkskSpkskP_0_111111121111111111111 (LR _) := ⟨by sapic_rule eventAcceptSgAgbpkskSpkskP_0_111111121111111111111⟩
theorem eventKeySgAb_0_1111111211111111111111_ok : RuleInvR P eventKeySgAb_0_1111111211111111111111 (LR _) := ⟨by sapic_rule eventKeySgAb_0_1111111211111111111111⟩
theorem p_0_11111112111111111111111_ok : RuleInvR P p_0_11111112111111111111111 (LR _) := ⟨by sapic_rule p_0_11111112111111111111111⟩
theorem p_0_111111121111111111112_ok : RuleInvR P p_0_111111121111111111112 (LR _) := ⟨by sapic_rule p_0_111111121111111111112⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Init_ok⟩
  · exact ⟨_, p_0__ok⟩
  · exact ⟨_, p_1__ok⟩
  · exact ⟨_, newskS_0_1_ok⟩
  · exact ⟨_, outpkskS_0_11_ok⟩
  · exact ⟨_, p_0_111_ok⟩
  · exact ⟨_, p_1_111_ok⟩
  · exact ⟨_, newskP_0_1111_ok⟩
  · exact ⟨_, outpkskP_0_11111_ok⟩
  · exact ⟨_, p_0_111111_ok⟩
  · exact ⟨_, p_1_111111_ok⟩
  · exact ⟨_, p_0_1111111_ok⟩
  · exact ⟨_, PpkskSskPpkskP_0_11111111_ok⟩
  · exact ⟨_, newa_0_111111111_ok⟩
  · exact ⟨_, outga_0_1111111111_ok⟩
  · exact ⟨_, insigopksB_0_11111111111_ok⟩
  · exact ⟨_, ifpkskSopks_0_111111111111_ok⟩
  · exact ⟨_, ifpkskSopks_1_111111111111_ok⟩
  · exact ⟨_, ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111_ok⟩
  · exact ⟨_, ifverifysigserversignhashpkskSgaBpkskStrue_1_1111111111111_ok⟩
  · exact ⟨_, eventAcceptPgaBpkskSpkskP_0_11111111111111_ok⟩
  · exact ⟨_, eventKeyPBa_0_111111111111111_ok⟩
  · exact ⟨_, outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_1111111111111111_ok⟩
  · exact ⟨_, inuserauthanswer_0_11111111111111111_ok⟩
  · exact ⟨_, ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_111111111111111111_ok⟩
  · exact ⟨_, ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_111111111111111111_ok⟩
  · exact ⟨_, eventAcceptPgaBpkskSpkskP_0_1111111111111111111_ok⟩
  · exact ⟨_, outsencuseranswerhashpkskSgaBsignhashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111_ok⟩
  · exact ⟨_, p_0_111111111111111111111_ok⟩
  · exact ⟨_, p_0_1111111111111111112_ok⟩
  · exact ⟨_, p_0_11111111111112_ok⟩
  · exact ⟨_, p_0_1111111111112_ok⟩
  · exact ⟨_, SskSpkskSpkskP_0_11111112_ok⟩
  · exact ⟨_, ingA_0_111111121_ok⟩
  · exact ⟨_, newb_0_1111111211_ok⟩
  · exact ⟨_, eventAcceptSgAgbpkskSpkskP_0_11111112111_ok⟩
  · exact ⟨_, outsignserversignhashpkskSgAgbskSpkskSgb_0_111111121111_ok⟩
  · exact ⟨_, inuserauth_0_1111111211111_ok⟩
  · exact ⟨_, letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_0_11111112111111_ok⟩
  · exact ⟨_, letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_1_11111112111111_ok⟩
  · exact ⟨_, letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_2_11111112111111_ok⟩
  · exact ⟨_, letuserauthpkskPmess_0_111111121111111_ok⟩
  · exact ⟨_, letuserauthpkskPmess_1_111111121111111_ok⟩
  · exact ⟨_, outsencuserauthpkokkdfStoPgAbhashpkskSgAgb_0_1111111211111111_ok⟩
  · exact ⟨_, insignans_0_11111112111111111_ok⟩
  · exact ⟨_, letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_0_111111121111111111_ok⟩
  · exact ⟨_, letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_1_111111121111111111_ok⟩
  · exact ⟨_, letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_2_111111121111111111_ok⟩
  · exact ⟨_, letuseranswerhashpkskSgAgbsigmess_0_1111111211111111111_ok⟩
  · exact ⟨_, letuseranswerhashpkskSgAgbsigmess_1_1111111211111111111_ok⟩
  · exact ⟨_, ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111_ok⟩
  · exact ⟨_, ifverifysighashpkskSgAgbpkskPtrue_1_11111112111111111111_ok⟩
  · exact ⟨_, eventAcceptSgAgbpkskSpkskP_0_111111121111111111111_ok⟩
  · exact ⟨_, eventKeySgAb_0_1111111211111111111111_ok⟩
  · exact ⟨_, p_0_11111112111111111111111_ok⟩
  · exact ⟨_, p_0_111111121111111111112_ok⟩

/-! ## The lemmas -/

/-- An action whose invariant names an action logged before it. -/
theorem logged_before {trP : ProofTrace} {i : Nat} {a : Action} (h : Logged a (trP.prefix i).erase) :
    ∃ j, j < i ∧ ActionAt trP.erase j (LAction.user a) := by
  obtain ⟨j, hj⟩ := h
  rw [Trace.erase_prefix] at hj
  obtain ⟨hji, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hji, hj'⟩

/-- **`injPS`**: P logs `AcceptP(gA, B, pkS, pkP)` after its check of the server's signature, whose
    signature predicate names an `AcceptS(gA, B, pkS, pkP2)` logged before. -/
theorem injPS_proof : injPS := by
  rintro tr h _ ⟨hpeq, -⟩ a b skS skP i hA
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hpeq
  obtain ⟨-, -, -, pkP2, hl⟩ := act_inv hinv hA
  obtain ⟨j, hji, hj⟩ := logged_before hl
  exact ⟨pkP2, j, hji, hj⟩

/-- **`injSP`**: S logs `AcceptS2(gA, gB, pkS, pkP)` after its check of the user's signature on
    `hash(<pkS, gA, gB>)`, whose signature predicate names an `AcceptP2(gA, gB, pkS, pkP)` logged before. -/
theorem injSP_proof : injSP := by
  rintro tr h _ ⟨hpeq, -⟩ a b skS skP i hA
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hpeq
  obtain ⟨-, -, -, j, hj⟩ := act_inv hinv hA
  exact logged_before ⟨j, hj⟩

end temp
