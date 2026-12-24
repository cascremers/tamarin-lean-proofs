/-
  Design document §14 item 31 (D99): `injPS` of `examples/sapic/export/SSH/ssh-with-one-forwarding.spthy`
  (SSH with one agent forwarding: the user `P`, the server `S`, and a remote user `remoteP` that receives
  its session secrets from `S` on the private channel `~remote`), on Tamarin's translation of the
  processes (101 rules), with Bob DyLean's methodology, without hypotheses.

  As in `SapicBigSshNoFwdProofs` (`ssh-without-forwarding`): the server keys `~skS` are secret, with the
  usage `uS`, and every other value is publishable (the user keys too: `P` signs any
  `<'nested', ms>` it is asked to). A server key signs `<'server_sign', hash(<pk(skS), A, B>)>` only after
  `AcceptS(A, B, pk(skS), pkP)`. Both `P` and `remoteP` log `AcceptP(A, B, pk(skS), pkP, t)` after their
  check `verify(sig, <'server_sign', hash(<pk(skS), A, B>)>, pk(skS)) = true` (`predicate_eq`) of a
  received `sig`, so an `AcceptS(A, B, pk(skS), pkP2)` was logged before.
-/
import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicBigSshOneFwd
import Distribution.examples.sapic.export.Shared.SapicBigKit
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted

/- Proof search treats `app`, the normalising constructor, as opaque (D281, design document
   §11.1 F1, §16.y): comparing two message terms never runs the normaliser. The kernel, which
   checks the proofs, is unaffected. -/
attribute [local irreducible] Tamarin.app

open DY Tamarin Tamarin.SapicBig
open Tamarin.Notation

namespace SSH

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the signature predicate -/

/-- The usage of the server keys `~skS`. -/
def uS : Usage := { type := "SshServerKey", tag := "", data := none }

/-- An action is logged in the trace. -/
def Logged (a : Action) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user a)

theorem Logged.later {a : Action} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : Logged a tr1) : Logged a tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- A server key signs `<'server_sign', hash(<pk(k), gA, gB>)>` after `AcceptS(gA, gB, pk(k), pkP)`. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k u m tr :=
    u = uS → ∃ gA gB pkP, m = ⟪pub "server_sign", hash(⟪pk(k), gA, gB⟫)⟫ ∧
        Logged (Action.AcceptS gA gB pk(k) pkP) tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    intro hu
    obtain ⟨a, b, c, hm, hl⟩ := h hu; exact ⟨a, b, c, hm, hl.later (Trace.erase.mono _ _ hle)⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A server key `~skS`: secret, with the usage `uS`. -/
structure KS (k : Bytes) (tr : ProofTrace) : Prop where
  inv : k.Invariant tr
  lab : k.label tr = Label.secret
  use : k.HasUsage uS tr

theorem KS.later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : KS k tr1) : KS k tr2 :=
  let ⟨a, b, c⟩ := lift3 hle ⟨h.1, h.2, h.3⟩; ⟨a, b, c⟩
theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h

theorem KS.ofFresh {k : Bytes} {tr : ProofTrace}
    (h : k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage uS tr) : KS k tr := ⟨h.1, h.2.1, h.2.2⟩
theorem pub_of_fresh {x : Bytes} {tr : ProofTrace} {u : Usage}
    (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage u tr) : x.Publishable tr :=
  ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem KS.usage {k : Bytes} {tr : ProofTrace} (h : KS k tr) : k.usage tr = uS := by
  rcases h.use with hu | hu
  · exact hu
  · rw [h.lab] at hu; exact (secret_not_pub hu).elim
theorem KS.not_pub {k : Bytes} {tr : ProofTrace} (h : KS k tr) : ¬ k.Publishable tr := fun hp => by
  have := hp.2; rw [h.lab] at this; exact secret_not_pub this

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_1 v_remote_1 => v_remote_1.Publishable tr
    | .Semistate_11 v_remote_1 => v_remote_1.Publishable tr
    | .State_11 v_remote_1 => v_remote_1.Publishable tr
    | .State_111 v_remote_1 v_skS_1 => v_remote_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_1111 v_remote_1 v_skS_1 => v_remote_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111 v_remote_1 v_skS_1 => v_remote_1.Publishable tr ∧ KS v_skS_1 tr
    | .Semistate_111111 v_remote_1 v_skS_1 => v_remote_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_111111 v_remote_1 v_skS_1 => v_remote_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_1111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_111111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .Semistate_1111111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_1111111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111111112 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_111111111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_111111111112 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_1111111111111 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_1111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_1111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ (∃ pkP2, Logged (Action.AcceptS (pub "g" ^ₜ v_a_1) v_B_1 pk(v_skS_1) pkP2) tr.erase)
    | .State_1111111111111111112 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_11111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_1111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr
    | .State_11111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_111111111111111111111112 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_1111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_11111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .Semistate_1111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_1111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_11111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_signreq_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_signreq_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .Let_111111111111111111111111111111 t0 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_signreq_1 v_userauth_answer_1 => t0.Publishable tr ∧ v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_signreq_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .Let_1111111111111111111111111111101 v_x_4 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_sig_1 v_signreq_1 v_userauth_answer_1 => v_x_4.Publishable tr ∧ v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_signreq_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_111111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_ms_1 v_sig_1 v_signreq_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_ms_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_signreq_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_1111111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_ms_1 v_sig_1 v_signreq_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_ms_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_signreq_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_11111111111111111111111111111111 v_a_1 v_remote_1 v_skP_1 v_skS_1 v_B_1 v_ms_1 v_sig_1 v_signreq_1 v_userauth_answer_1 => v_a_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_B_1.Publishable tr ∧ v_ms_1.Publishable tr ∧ v_sig_1.Publishable tr ∧ v_signreq_1.Publishable tr ∧ v_userauth_answer_1.Publishable tr
    | .State_1111111111121 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .State_11111111111211 v_remote_1 v_skP_1 v_skS_1 v_A_2 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A_2.Publishable tr
    | .State_111111111112111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A_2.Publishable tr
    | .State_1111111111121111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A_2.Publishable tr
    | .State_11111111111211111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A_2.Publishable tr ∧ Logged (Action.AcceptS v_A_2 (pub "g" ^ₜ v_b_1) pk(v_skS_1) pk(v_skP_1)) tr.erase
    | .State_111111111112111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A_2.Publishable tr ∧ Logged (Action.AcceptS v_A_2 (pub "g" ^ₜ v_b_1) pk(v_skS_1) pk(v_skP_1)) tr.erase
    | .State_1111111111121111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A_2.Publishable tr
    | .State_11111111111211111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_userauth_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .Let_111111111112111111111 t0 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_userauth_1 v_A_2 => t0.Publishable tr ∧ v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .Let_1111111111121111111101 v_x_4 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_userauth_1 v_A_2 => v_x_4.Publishable tr ∧ v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .State_111111111112111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_userauth_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .State_1111111111121111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_userauth_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .State_11111111111211111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_signans_1 v_userauth_1 v_A_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .Let_111111111112111111111111 t0 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_signans_1 v_userauth_1 v_A_2 => t0.Publishable tr ∧ v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .Let_1111111111121111111111101 v_x_4 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_signans_1 v_userauth_1 v_A_2 => v_x_4.Publishable tr ∧ v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr
    | .State_111111111112111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_1111111111121111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_11111111111211111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_11111111111211111111111112 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_111111111112111111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_1111111111121111111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_11111111111211111111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_11111111111211111111111111112 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .Message v_remote_1 t1 => v_remote_1.Publishable tr ∧ t1.Publishable tr
    | .Semistate_111111111112111111111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_111111111112111111111111111111 v_b_1 v_remote_1 v_skP_1 v_skS_1 v_nestlvl_1 v_signans_1 v_userauth_1 v_A_2 v_sig2_2 => v_b_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_nestlvl_1.Publishable tr ∧ v_signans_1.Publishable tr ∧ v_userauth_1.Publishable tr ∧ v_A_2.Publishable tr ∧ v_sig2_2.Publishable tr
    | .State_111111111121 v_remote_1 v_skP_1 v_skS_1 => v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .Let_1111111111211 v_x_2 v_remote_1 v_skP_1 v_skS_1 => v_x_2.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr
    | .Ack v_remote_1 v_x_2 => v_remote_1.Publishable tr ∧ v_x_2.Publishable tr
    | .State_1111111111211 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 => v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr
    | .State_11111111112111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr
    | .State_111111111121111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr
    | .State_1111111111211111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr
    | .State_11111111112111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr
    | .State_111111111121111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_1111111111211111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr ∧ (∃ pkP2, Logged (Action.AcceptS (pub "g" ^ₜ v_aR_1) v_B_3 pk(v_skS_1) pkP2) tr.erase)
    | .State_1111111111211111112 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_11111111112111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_111111111121111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_1111111111211111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_11111111112111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_userauth_answer_2 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_111111111121111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_userauth_answer_2 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_111111111121111111111112 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_userauth_answer_2 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_1111111111211111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_userauth_answer_2 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_11111111112111111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .Let_111111111121111111111111111 t0 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 => t0.Publishable tr ∧ v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .Let_1111111111211111111111111101 v_x_4 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 => v_x_4.Publishable tr ∧ v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr
    | .State_111111111121111111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 v_sig2_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr ∧ v_sig2_3.Publishable tr
    | .State_1111111111211111111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 v_sig2_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr ∧ v_sig2_3.Publishable tr
    | .State_1111111111211111111111111112 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 v_sig2_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr ∧ v_sig2_3.Publishable tr
    | .State_11111111112111111111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 v_sig2_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr ∧ v_sig2_3.Publishable tr
    | .State_111111111121111111111111111111 v_aR_1 v_b2_1 v_remote_1 v_skP_1 v_skS_1 v_A2_1 v_pkP_1 v_signans_2 v_userauth_answer_2 v_B_3 v_sig_3 v_sig2_3 => v_aR_1.Publishable tr ∧ v_b2_1.Publishable tr ∧ v_remote_1.Publishable tr ∧ v_skP_1.Publishable tr ∧ KS v_skS_1 tr ∧ v_A2_1.Publishable tr ∧ v_pkP_1.Publishable tr ∧ v_signans_2.Publishable tr ∧ v_userauth_answer_2.Publishable tr ∧ v_B_3.Publishable tr ∧ v_sig_3.Publishable tr ∧ v_sig2_3.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f <;> split_hyps <;> split_conj <;>
      first
      | exact pub_later hle (by with_reducible assumption)
      | exact KS.later hle (by with_reducible assumption)
      | exact Logged.later he (by with_reducible assumption)
      | exact ⟨_, Logged.later he (by with_reducible assumption)⟩

/-- `AcceptP(gA, B, pkS, pkP, t)`: an `AcceptS(gA, B, pkS, pkP2)` is logged before. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AcceptP gA gB pkS _ _ => ∃ pkP2, Logged (Action.AcceptS gA gB pkS pkP2) tr.erase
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
  · exact hp hk.usage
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
  exact sign_publishable hm.1 hk.inv (.inl fun _ => ⟨gA, gB, pkP, rfl, hl⟩)

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace before the step. -/
syntax "atom_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| atom_tac) => `(tactic| first
      | with_reducible assumption
      | exact pub_of_fresh hf0
      | exact KS.ofFresh hf0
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

/-- **S signs** `<'server_sign', hash(<pk(skS), A, g^b>)>` after its `AcceptS`. -/
theorem outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111_ok :
    RuleInvR P outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111 (LR _) := ⟨by
  sapic_pre outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111
  have hsig := signS_pub ‹KS σ.«skS.1» tr› ‹Logged _ _› ‹σ.«A.2».Publishable tr› (by pubt)
  sapic_post outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111⟩

set_option hygiene false in
/-- **A check of the server's signature** (`predicate_eq`) by `P` or `remoteP`: the received
    `sig = sign(<'server_sign', h>, skS)` has a secret key, so `AcceptS(A, B, pk(skS), pkP2)` was logged. -/
macro "server_check " r:ident s:term : tactic => `(tactic| (
  sapic_pre $r
  refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv],
    fun tr' hle hinv' hlog hP => ⟨?_, by simp [$r:ident]⟩⟩
  have he := hP _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  have hsp := verify_true he ▸ (‹($s).Publishable tr› : ($s).Publishable tr)
  obtain ⟨gA, gB, pkP, hm, hl⟩ := sigS_of_pub ‹KS σ.«skS.1» tr› hsp
  have h3 := tuple_inj sig_known rfl (by simp) hm
  simp only [List.cons.injEq, and_true, true_and] at h3
  have h4 := Sym.inj_hash h3
  simp only [List.cons.injEq, and_true] at h4
  obtain ⟨-, h1, h2⟩ := tuple3_inj h4
  rule_concs $r
  split_conj
  all_goals first
    | (rw [h1, h2]; exact ⟨pkP, hl.later (Trace.erase.mono _ _ hle)⟩)
    | conc_atom $r))

theorem ifverifysigserversignhashpkskSgaBpkskStrue_0_111111111111111111_ok :
    RuleInvR P ifverifysigserversignhashpkskSgaBpkskStrue_0_111111111111111111 (LR _) := ⟨by
  server_check ifverifysigserversignhashpkskSgaBpkskStrue_0_111111111111111111 σ.«sig.1»⟩

theorem ifverifysigserversignhashpkskSgaRBpkskStrue_0_111111111121111111_ok :
    RuleInvR P ifverifysigserversignhashpkskSgaRBpkskStrue_0_111111111121111111 (LR _) := ⟨by
  server_check ifverifysigserversignhashpkskSgaRBpkskStrue_0_111111111121111111 σ.«sig.3»⟩

theorem Init_ok : RuleInvR P Init (LR _) := ⟨by sapic_rule Init⟩
theorem newremotechannel_0__ok : RuleInvR P newremotechannel_0_ (LR _) := ⟨by sapic_rule newremotechannel_0_⟩
theorem p_0_1_ok : RuleInvR P p_0_1 (LR _) := ⟨by sapic_rule p_0_1⟩
theorem p_1_1_ok : RuleInvR P p_1_1 (LR _) := ⟨by sapic_rule p_1_1⟩
theorem newskS_0_11_ok : RuleInvR P newskS_0_11 (fun _ _ => (fun _ => Label.secret, fun _ => uS)) := ⟨by sapic_rule newskS_0_11⟩
theorem eventKeyskS_0_111_ok : RuleInvR P eventKeyskS_0_111 (LR _) := ⟨by sapic_rule eventKeyskS_0_111⟩
theorem outpkskS_0_1111_ok : RuleInvR P outpkskS_0_1111 (LR _) := ⟨by sapic_rule outpkskS_0_1111⟩
theorem p_0_11111_ok : RuleInvR P p_0_11111 (LR _) := ⟨by sapic_rule p_0_11111⟩
theorem p_1_11111_ok : RuleInvR P p_1_11111 (LR _) := ⟨by sapic_rule p_1_11111⟩
theorem newskP_0_111111_ok : RuleInvR P newskP_0_111111 (LR _) := ⟨by sapic_rule newskP_0_111111⟩
theorem eventKeyskP_0_1111111_ok : RuleInvR P eventKeyskP_0_1111111 (LR _) := ⟨by sapic_rule eventKeyskP_0_1111111⟩
theorem outpkskP_0_11111111_ok : RuleInvR P outpkskP_0_11111111 (LR _) := ⟨by sapic_rule outpkskP_0_11111111⟩
theorem p_0_111111111_ok : RuleInvR P p_0_111111111 (LR _) := ⟨by sapic_rule p_0_111111111⟩
theorem p_1_111111111_ok : RuleInvR P p_1_111111111 (LR _) := ⟨by sapic_rule p_1_111111111⟩
theorem p_0_1111111111_ok : RuleInvR P p_0_1111111111 (LR _) := ⟨by sapic_rule p_0_1111111111⟩
theorem p_0_11111111111_ok : RuleInvR P p_0_11111111111 (LR _) := ⟨by sapic_rule p_0_11111111111⟩
theorem PpkskSskPpkskP_0_111111111111_ok : RuleInvR P PpkskSskPpkskP_0_111111111111 (LR _) := ⟨by sapic_rule PpkskSskPpkskP_0_111111111111⟩
theorem newa_0_1111111111111_ok : RuleInvR P newa_0_1111111111111 (LR _) := ⟨by sapic_rule newa_0_1111111111111⟩
theorem eventSharea_0_11111111111111_ok : RuleInvR P eventSharea_0_11111111111111 (LR _) := ⟨by sapic_rule eventSharea_0_11111111111111⟩
theorem eventHonnestga_0_111111111111111_ok : RuleInvR P eventHonnestga_0_111111111111111 (LR _) := ⟨by sapic_rule eventHonnestga_0_111111111111111⟩
theorem outga_0_1111111111111111_ok : RuleInvR P outga_0_1111111111111111 (LR _) := ⟨by sapic_rule outga_0_1111111111111111⟩
theorem insigpkskSB_0_11111111111111111_ok : RuleInvR P insigpkskSB_0_11111111111111111 (LR _) := ⟨by sapic_rule insigpkskSB_0_11111111111111111⟩
theorem ifverifysigserversignhashpkskSgaBpkskStrue_1_111111111111111111_ok : RuleInvR P ifverifysigserversignhashpkskSgaBpkskStrue_1_111111111111111111 (LR _) := ⟨by sapic_rule ifverifysigserversignhashpkskSgaBpkskStrue_1_111111111111111111⟩
theorem eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111_ok : RuleInvR P eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111 (LR _) := ⟨by sapic_rule eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111⟩
theorem eventKeyPBa_0_11111111111111111111_ok : RuleInvR P eventKeyPBa_0_11111111111111111111 (LR _) := ⟨by sapic_rule eventKeyPBa_0_11111111111111111111⟩
theorem outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_111111111111111111111_ok : RuleInvR P outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_111111111111111111111 (LR _) := ⟨by sapic_rule outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_111111111111111111111⟩
theorem inuserauthanswer_0_1111111111111111111111_ok : RuleInvR P inuserauthanswer_0_1111111111111111111111 (LR _) := ⟨by sapic_rule inuserauthanswer_0_1111111111111111111111⟩
theorem ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_11111111111111111111111_ok : RuleInvR P ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_11111111111111111111111 (LR _) := ⟨by sapic_rule ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_11111111111111111111111⟩
theorem ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_11111111111111111111111_ok : RuleInvR P ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_11111111111111111111111 (LR _) := ⟨by sapic_rule ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_11111111111111111111111⟩
theorem eventSigsignsourcehashpkskSgaBskP_0_111111111111111111111111_ok : RuleInvR P eventSigsignsourcehashpkskSgaBskP_0_111111111111111111111111 (LR _) := ⟨by sapic_rule eventSigsignsourcehashpkskSgaBskP_0_111111111111111111111111⟩
theorem eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111111111_ok : RuleInvR P eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111111111 (LR _) := ⟨by sapic_rule eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111111111⟩
theorem outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111111111_ok : RuleInvR P outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111111111 (LR _) := ⟨by sapic_rule outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111111111⟩
theorem p_0_111111111111111111111111111_ok : RuleInvR P p_0_111111111111111111111111111 (LR _) := ⟨by sapic_rule p_0_111111111111111111111111111⟩
theorem p_1_111111111111111111111111111_ok : RuleInvR P p_1_111111111111111111111111111 (LR _) := ⟨by sapic_rule p_1_111111111111111111111111111⟩
theorem insignreq_0_1111111111111111111111111111_ok : RuleInvR P insignreq_0_1111111111111111111111111111 (LR _) := ⟨by sapic_rule insignreq_0_1111111111111111111111111111⟩
theorem letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_11111111111111111111111111111_ok : RuleInvR P letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_11111111111111111111111111111 (LR _) := ⟨by sapic_rule letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_11111111111111111111111111111⟩
theorem letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_11111111111111111111111111111_ok : RuleInvR P letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_11111111111111111111111111111 (LR _) := ⟨by sapic_rule letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_11111111111111111111111111111⟩
theorem letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_11111111111111111111111111111_ok : RuleInvR P letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_11111111111111111111111111111 (LR _) := ⟨by sapic_rule letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_11111111111111111111111111111⟩
theorem eventSigsignnestedmsskP_0_111111111111111111111111111111_ok : RuleInvR P eventSigsignnestedmsskP_0_111111111111111111111111111111 (LR _) := ⟨by sapic_rule eventSigsignnestedmsskP_0_111111111111111111111111111111⟩
theorem outsencsignnestedmsskPsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111111_ok : RuleInvR P outsencsignnestedmsskPsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111111 (LR _) := ⟨by sapic_rule outsencsignnestedmsskPsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111111⟩
theorem p_0_11111111111111111111111111111111_ok : RuleInvR P p_0_11111111111111111111111111111111 (LR _) := ⟨by sapic_rule p_0_11111111111111111111111111111111⟩
theorem p_0_111111111111111111111112_ok : RuleInvR P p_0_111111111111111111111112 (LR _) := ⟨by sapic_rule p_0_111111111111111111111112⟩
theorem p_0_1111111111111111112_ok : RuleInvR P p_0_1111111111111111112 (LR _) := ⟨by sapic_rule p_0_1111111111111111112⟩
theorem SskSpkskSpkskPremotechannel_0_111111111112_ok : RuleInvR P SskSpkskSpkskPremotechannel_0_111111111112 (LR _) := ⟨by sapic_rule SskSpkskSpkskPremotechannel_0_111111111112⟩
theorem inA_0_1111111111121_ok : RuleInvR P inA_0_1111111111121 (LR _) := ⟨by sapic_rule inA_0_1111111111121⟩
theorem newb_0_11111111111211_ok : RuleInvR P newb_0_11111111111211 (LR _) := ⟨by sapic_rule newb_0_11111111111211⟩
theorem eventShareb_0_111111111112111_ok : RuleInvR P eventShareb_0_111111111112111 (LR _) := ⟨by sapic_rule eventShareb_0_111111111112111⟩
theorem eventAcceptSAgbpkskSpkskP_0_1111111111121111_ok : RuleInvR P eventAcceptSAgbpkskSpkskP_0_1111111111121111 (LR _) := ⟨by sapic_rule eventAcceptSAgbpkskSpkskP_0_1111111111121111⟩
theorem eventSigsignserversignhashpkskSAgbskS_0_11111111111211111_ok : RuleInvR P eventSigsignserversignhashpkskSAgbskS_0_11111111111211111 (LR _) := ⟨by sapic_rule eventSigsignserversignhashpkskSAgbskS_0_11111111111211111⟩
theorem inuserauth_0_1111111111121111111_ok : RuleInvR P inuserauth_0_1111111111121111111 (LR _) := ⟨by sapic_rule inuserauth_0_1111111111121111111⟩
theorem letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111_ok : RuleInvR P letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111 (LR _) := ⟨by sapic_rule letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111⟩
theorem letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111_ok : RuleInvR P letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111 (LR _) := ⟨by sapic_rule letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111⟩
theorem letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111_ok : RuleInvR P letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111 (LR _) := ⟨by sapic_rule letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111⟩
theorem outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111_ok : RuleInvR P outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111 (LR _) := ⟨by sapic_rule outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111⟩
theorem insignans_0_1111111111121111111111_ok : RuleInvR P insignans_0_1111111111121111111111 (LR _) := ⟨by sapic_rule insignans_0_1111111111121111111111⟩
theorem letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111_ok : RuleInvR P letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111 (LR _) := ⟨by sapic_rule letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111⟩
theorem letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111_ok : RuleInvR P letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111 (LR _) := ⟨by sapic_rule letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111⟩
theorem letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111_ok : RuleInvR P letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111 (LR _) := ⟨by sapic_rule letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111⟩
theorem eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111_ok : RuleInvR P eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111 (LR _) := ⟨by sapic_rule eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111⟩
theorem ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111_ok : RuleInvR P ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111 (LR _) := ⟨by sapic_rule ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111⟩
theorem ifverifysignestlvlhashpkskSAgbpkskPtrue_1_1111111111121111111111111_ok : RuleInvR P ifverifysignestlvlhashpkskSAgbpkskPtrue_1_1111111111121111111111111 (LR _) := ⟨by sapic_rule ifverifysignestlvlhashpkskSAgbpkskPtrue_1_1111111111121111111111111⟩
theorem eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111_ok : RuleInvR P eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111 (LR _) := ⟨by sapic_rule eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111⟩
theorem eventKeySAb_0_111111111112111111111111111_ok : RuleInvR P eventKeySAb_0_111111111112111111111111111 (LR _) := ⟨by sapic_rule eventKeySAb_0_111111111112111111111111111⟩
theorem ifnestlvlsource_0_1111111111121111111111111111_ok : RuleInvR P ifnestlvlsource_0_1111111111121111111111111111 (LR _) := ⟨by sapic_rule ifnestlvlsource_0_1111111111121111111111111111⟩
theorem ifnestlvlsource_1_1111111111121111111111111111_ok : RuleInvR P ifnestlvlsource_1_1111111111121111111111111111 (LR _) := ⟨by sapic_rule ifnestlvlsource_1_1111111111121111111111111111⟩
theorem outremotechannelpkskPbA_0_11111111111211111111111111111_ok : RuleInvR P outremotechannelpkskPbA_0_11111111111211111111111111111 (LR _) := ⟨by sapic_rule outremotechannelpkskPbA_0_11111111111211111111111111111⟩
theorem outremotechannelpkskPbA_1_11111111111211111111111111111_ok : RuleInvR P outremotechannelpkskPbA_1_11111111111211111111111111111 (LR _) := ⟨by sapic_rule outremotechannelpkskPbA_1_11111111111211111111111111111⟩
theorem p_0_111111111112111111111111111111_ok : RuleInvR P p_0_111111111112111111111111111111 (LR _) := ⟨by sapic_rule p_0_111111111112111111111111111111⟩
theorem p_0_11111111111211111111111111112_ok : RuleInvR P p_0_11111111111211111111111111112 (LR _) := ⟨by sapic_rule p_0_11111111111211111111111111112⟩
theorem p_0_11111111111211111111111112_ok : RuleInvR P p_0_11111111111211111111111112 (LR _) := ⟨by sapic_rule p_0_11111111111211111111111112⟩
theorem remotePpkskSremotechannel_0_11111111112_ok : RuleInvR P remotePpkskSremotechannel_0_11111111112 (LR _) := ⟨by sapic_rule remotePpkskSremotechannel_0_11111111112⟩
theorem inremotechannelpkPbA_0_111111111121_ok : RuleInvR P inremotechannelpkPbA_0_111111111121 (LR _) := ⟨by sapic_rule inremotechannelpkPbA_0_111111111121⟩
theorem inremotechannelpkPbA_1_111111111121_ok : RuleInvR P inremotechannelpkPbA_1_111111111121 (LR _) := ⟨by sapic_rule inremotechannelpkPbA_1_111111111121⟩
theorem newaR_0_1111111111211_ok : RuleInvR P newaR_0_1111111111211 (LR _) := ⟨by sapic_rule newaR_0_1111111111211⟩
theorem eventShareaR_0_11111111112111_ok : RuleInvR P eventShareaR_0_11111111112111 (LR _) := ⟨by sapic_rule eventShareaR_0_11111111112111⟩
theorem eventHonnestgaR_0_111111111121111_ok : RuleInvR P eventHonnestgaR_0_111111111121111 (LR _) := ⟨by sapic_rule eventHonnestgaR_0_111111111121111⟩
theorem outgaR_0_1111111111211111_ok : RuleInvR P outgaR_0_1111111111211111 (LR _) := ⟨by sapic_rule outgaR_0_1111111111211111⟩
theorem insigpkskSB_0_11111111112111111_ok : RuleInvR P insigpkskSB_0_11111111112111111 (LR _) := ⟨by sapic_rule insigpkskSB_0_11111111112111111⟩
theorem ifverifysigserversignhashpkskSgaRBpkskStrue_1_111111111121111111_ok : RuleInvR P ifverifysigserversignhashpkskSgaRBpkskStrue_1_111111111121111111 (LR _) := ⟨by sapic_rule ifverifysigserversignhashpkskSgaRBpkskStrue_1_111111111121111111⟩
theorem eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111_ok : RuleInvR P eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111 (LR _) := ⟨by sapic_rule eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111⟩
theorem eventKeyPBaR_0_11111111112111111111_ok : RuleInvR P eventKeyPBaR_0_11111111112111111111 (LR _) := ⟨by sapic_rule eventKeyPBaR_0_11111111112111111111⟩
theorem outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_111111111121111111111_ok : RuleInvR P outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_111111111121111111111 (LR _) := ⟨by sapic_rule outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_111111111121111111111⟩
theorem inuserauthanswer_0_1111111111211111111111_ok : RuleInvR P inuserauthanswer_0_1111111111211111111111 (LR _) := ⟨by sapic_rule inuserauthanswer_0_1111111111211111111111⟩
theorem ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_11111111112111111111111_ok : RuleInvR P ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_11111111112111111111111 (LR _) := ⟨by sapic_rule ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_11111111112111111111111⟩
theorem ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_1_11111111112111111111111_ok : RuleInvR P ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_1_11111111112111111111111 (LR _) := ⟨by sapic_rule ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_1_11111111112111111111111⟩
theorem outsencnestedhashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_111111111121111111111111_ok : RuleInvR P outsencnestedhashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_111111111121111111111111 (LR _) := ⟨by sapic_rule outsencnestedhashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_111111111121111111111111⟩
theorem insignans_0_1111111111211111111111111_ok : RuleInvR P insignans_0_1111111111211111111111111 (LR _) := ⟨by sapic_rule insignans_0_1111111111211111111111111⟩
theorem letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_11111111112111111111111111_ok : RuleInvR P letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_11111111112111111111111111 (LR _) := ⟨by sapic_rule letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_11111111112111111111111111⟩
theorem letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_11111111112111111111111111_ok : RuleInvR P letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_11111111112111111111111111 (LR _) := ⟨by sapic_rule letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_11111111112111111111111111⟩
theorem letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_11111111112111111111111111_ok : RuleInvR P letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_11111111112111111111111111 (LR _) := ⟨by sapic_rule letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_11111111112111111111111111⟩
theorem ifverifysignestedhashpkskSgaRBpkPtrue_0_111111111121111111111111111_ok : RuleInvR P ifverifysignestedhashpkskSgaRBpkPtrue_0_111111111121111111111111111 (LR _) := ⟨by sapic_rule ifverifysignestedhashpkskSgaRBpkPtrue_0_111111111121111111111111111⟩
theorem ifverifysignestedhashpkskSgaRBpkPtrue_1_111111111121111111111111111_ok : RuleInvR P ifverifysignestedhashpkskSgaRBpkPtrue_1_111111111121111111111111111 (LR _) := ⟨by sapic_rule ifverifysignestedhashpkskSgaRBpkPtrue_1_111111111121111111111111111⟩
theorem eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111111111111_ok : RuleInvR P eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111111111111 (LR _) := ⟨by sapic_rule eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111111111111⟩
theorem outsencuseranswernestedsigkdfPtoSBaRhashpkskSgaRB_0_11111111112111111111111111111_ok : RuleInvR P outsencuseranswernestedsigkdfPtoSBaRhashpkskSgaRB_0_11111111112111111111111111111 (LR _) := ⟨by sapic_rule outsencuseranswernestedsigkdfPtoSBaRhashpkskSgaRB_0_11111111112111111111111111111⟩
theorem p_0_111111111121111111111111111111_ok : RuleInvR P p_0_111111111121111111111111111111 (LR _) := ⟨by sapic_rule p_0_111111111121111111111111111111⟩
theorem p_0_1111111111211111111111111112_ok : RuleInvR P p_0_1111111111211111111111111112 (LR _) := ⟨by sapic_rule p_0_1111111111211111111111111112⟩
theorem p_0_111111111121111111111112_ok : RuleInvR P p_0_111111111121111111111112 (LR _) := ⟨by sapic_rule p_0_111111111121111111111112⟩
theorem p_0_1111111111211111112_ok : RuleInvR P p_0_1111111111211111112 (LR _) := ⟨by sapic_rule p_0_1111111111211111112⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Init_ok⟩
  · exact ⟨_, newremotechannel_0__ok⟩
  · exact ⟨_, p_0_1_ok⟩
  · exact ⟨_, p_1_1_ok⟩
  · exact ⟨_, newskS_0_11_ok⟩
  · exact ⟨_, eventKeyskS_0_111_ok⟩
  · exact ⟨_, outpkskS_0_1111_ok⟩
  · exact ⟨_, p_0_11111_ok⟩
  · exact ⟨_, p_1_11111_ok⟩
  · exact ⟨_, newskP_0_111111_ok⟩
  · exact ⟨_, eventKeyskP_0_1111111_ok⟩
  · exact ⟨_, outpkskP_0_11111111_ok⟩
  · exact ⟨_, p_0_111111111_ok⟩
  · exact ⟨_, p_1_111111111_ok⟩
  · exact ⟨_, p_0_1111111111_ok⟩
  · exact ⟨_, p_0_11111111111_ok⟩
  · exact ⟨_, PpkskSskPpkskP_0_111111111111_ok⟩
  · exact ⟨_, newa_0_1111111111111_ok⟩
  · exact ⟨_, eventSharea_0_11111111111111_ok⟩
  · exact ⟨_, eventHonnestga_0_111111111111111_ok⟩
  · exact ⟨_, outga_0_1111111111111111_ok⟩
  · exact ⟨_, insigpkskSB_0_11111111111111111_ok⟩
  · exact ⟨_, ifverifysigserversignhashpkskSgaBpkskStrue_0_111111111111111111_ok⟩
  · exact ⟨_, ifverifysigserversignhashpkskSgaBpkskStrue_1_111111111111111111_ok⟩
  · exact ⟨_, eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111_ok⟩
  · exact ⟨_, eventKeyPBa_0_11111111111111111111_ok⟩
  · exact ⟨_, outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_111111111111111111111_ok⟩
  · exact ⟨_, inuserauthanswer_0_1111111111111111111111_ok⟩
  · exact ⟨_, ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_11111111111111111111111_ok⟩
  · exact ⟨_, ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_11111111111111111111111_ok⟩
  · exact ⟨_, eventSigsignsourcehashpkskSgaBskP_0_111111111111111111111111_ok⟩
  · exact ⟨_, eventAcceptPgaBpkskSpkskPsource_0_1111111111111111111111111_ok⟩
  · exact ⟨_, outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111111111_ok⟩
  · exact ⟨_, p_0_111111111111111111111111111_ok⟩
  · exact ⟨_, p_1_111111111111111111111111111_ok⟩
  · exact ⟨_, insignreq_0_1111111111111111111111111111_ok⟩
  · exact ⟨_, letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_11111111111111111111111111111_ok⟩
  · exact ⟨_, letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_11111111111111111111111111111_ok⟩
  · exact ⟨_, letnestedmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_11111111111111111111111111111_ok⟩
  · exact ⟨_, eventSigsignnestedmsskP_0_111111111111111111111111111111_ok⟩
  · exact ⟨_, outsencsignnestedmsskPsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111111_ok⟩
  · exact ⟨_, p_0_11111111111111111111111111111111_ok⟩
  · exact ⟨_, p_0_111111111111111111111112_ok⟩
  · exact ⟨_, p_0_1111111111111111112_ok⟩
  · exact ⟨_, SskSpkskSpkskPremotechannel_0_111111111112_ok⟩
  · exact ⟨_, inA_0_1111111111121_ok⟩
  · exact ⟨_, newb_0_11111111111211_ok⟩
  · exact ⟨_, eventShareb_0_111111111112111_ok⟩
  · exact ⟨_, eventAcceptSAgbpkskSpkskP_0_1111111111121111_ok⟩
  · exact ⟨_, eventSigsignserversignhashpkskSAgbskS_0_11111111111211111_ok⟩
  · exact ⟨_, outsignserversignhashpkskSAgbskSpkskSgb_0_111111111112111111_ok⟩
  · exact ⟨_, inuserauth_0_1111111111121111111_ok⟩
  · exact ⟨_, letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111111211111111_ok⟩
  · exact ⟨_, letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111111211111111_ok⟩
  · exact ⟨_, letuserauthpkskPsdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111111211111111_ok⟩
  · exact ⟨_, outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_111111111112111111111_ok⟩
  · exact ⟨_, insignans_0_1111111111121111111111_ok⟩
  · exact ⟨_, letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_11111111111211111111111_ok⟩
  · exact ⟨_, letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_11111111111211111111111_ok⟩
  · exact ⟨_, letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_11111111111211111111111_ok⟩
  · exact ⟨_, eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_111111111112111111111111_ok⟩
  · exact ⟨_, ifverifysignestlvlhashpkskSAgbpkskPtrue_0_1111111111121111111111111_ok⟩
  · exact ⟨_, ifverifysignestlvlhashpkskSAgbpkskPtrue_1_1111111111121111111111111_ok⟩
  · exact ⟨_, eventAcceptSAgbpkskSpkskPnestlvl_0_11111111111211111111111111_ok⟩
  · exact ⟨_, eventKeySAb_0_111111111112111111111111111_ok⟩
  · exact ⟨_, ifnestlvlsource_0_1111111111121111111111111111_ok⟩
  · exact ⟨_, ifnestlvlsource_1_1111111111121111111111111111_ok⟩
  · exact ⟨_, outremotechannelpkskPbA_0_11111111111211111111111111111_ok⟩
  · exact ⟨_, outremotechannelpkskPbA_1_11111111111211111111111111111_ok⟩
  · exact ⟨_, p_0_111111111112111111111111111111_ok⟩
  · exact ⟨_, p_0_11111111111211111111111111112_ok⟩
  · exact ⟨_, p_0_11111111111211111111111112_ok⟩
  · exact ⟨_, remotePpkskSremotechannel_0_11111111112_ok⟩
  · exact ⟨_, inremotechannelpkPbA_0_111111111121_ok⟩
  · exact ⟨_, inremotechannelpkPbA_1_111111111121_ok⟩
  · exact ⟨_, newaR_0_1111111111211_ok⟩
  · exact ⟨_, eventShareaR_0_11111111112111_ok⟩
  · exact ⟨_, eventHonnestgaR_0_111111111121111_ok⟩
  · exact ⟨_, outgaR_0_1111111111211111_ok⟩
  · exact ⟨_, insigpkskSB_0_11111111112111111_ok⟩
  · exact ⟨_, ifverifysigserversignhashpkskSgaRBpkskStrue_0_111111111121111111_ok⟩
  · exact ⟨_, ifverifysigserversignhashpkskSgaRBpkskStrue_1_111111111121111111_ok⟩
  · exact ⟨_, eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111_ok⟩
  · exact ⟨_, eventKeyPBaR_0_11111111112111111111_ok⟩
  · exact ⟨_, outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_111111111121111111111_ok⟩
  · exact ⟨_, inuserauthanswer_0_1111111111211111111111_ok⟩
  · exact ⟨_, ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_11111111112111111111111_ok⟩
  · exact ⟨_, ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_1_11111111112111111111111_ok⟩
  · exact ⟨_, outsencnestedhashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_111111111121111111111111_ok⟩
  · exact ⟨_, insignans_0_1111111111211111111111111_ok⟩
  · exact ⟨_, letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_11111111112111111111111111_ok⟩
  · exact ⟨_, letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_11111111112111111111111111_ok⟩
  · exact ⟨_, letsigsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_11111111112111111111111111_ok⟩
  · exact ⟨_, ifverifysignestedhashpkskSgaRBpkPtrue_0_111111111121111111111111111_ok⟩
  · exact ⟨_, ifverifysignestedhashpkskSgaRBpkPtrue_1_111111111121111111111111111_ok⟩
  · exact ⟨_, eventAcceptPgaRBpkskSpkPnested_0_1111111111211111111111111111_ok⟩
  · exact ⟨_, outsencuseranswernestedsigkdfPtoSBaRhashpkskSgaRB_0_11111111112111111111111111111_ok⟩
  · exact ⟨_, p_0_111111111121111111111111111111_ok⟩
  · exact ⟨_, p_0_1111111111211111111111111112_ok⟩
  · exact ⟨_, p_0_111111111121111111111112_ok⟩
  · exact ⟨_, p_0_1111111111211111112_ok⟩

/-! ## The lemmas -/

/-- An action whose invariant names an action logged before it. -/
theorem logged_before {trP : ProofTrace} {i : Nat} {a : Action} (h : Logged a (trP.prefix i).erase) :
    ∃ j, j < i ∧ ActionAt trP.erase j (LAction.user a) := by
  obtain ⟨j, hj⟩ := h
  rw [Trace.erase_prefix] at hj
  obtain ⟨hji, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hji, hj'⟩

/-- **`injPS`**: `P` and `remoteP` log `AcceptP(A, B, pkS, pkP, t)` after their check of the server's
    signature, whose signature predicate names an `AcceptS(A, B, pkS, pkP2)` logged before. -/
theorem injPS_proof : injPS := by
  rintro tr h _ ⟨hpeq, -⟩ a b skS skP t i hA
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hpeq
  obtain ⟨-, -, -, pkP2, hl⟩ := act_inv hinv hA
  obtain ⟨j, hji, hj⟩ := logged_before hl
  exact ⟨pkP2, j, hji, hj⟩

end SSH
