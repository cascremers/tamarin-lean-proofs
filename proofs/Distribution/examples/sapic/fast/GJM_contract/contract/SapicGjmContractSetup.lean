/-
  Setup for `SapicGjmContractProofs` (labels, usages, fact and action invariants). Design document
  §14 item 31, §16 (D70, D152, D208): the lemma `aborted_and_resolved_exclusive` of
  `examples/sapic/fast/GJM-contract/contract.spthy` (the contract-signing protocol of Garay,
  Jakobsson and MacKenzie, as a SAPIC process), on Tamarin's translation of the processes, proven
  with Bob DyLean's methodology, without hypotheses.

  The trusted party (TTP, `!(new skT; out(pk(skT)); …)`) answers abort and resolve requests: each
  answer is a critical section on the contract `ct` (`lock ct; lookup ct …; insert ct, …; event …;
  unlock ct`) that runs only if the store has no entry for `ct` (`IsNotSet(ct)`, restriction
  `set_notin`), and then outputs a signature under `skT`. The witnesses `WitnessAbort` and
  `WitnessResolved` log `AbortCert(ct)` and `ResolveCert(ct)` for a signature of the TTP of the
  shape of an abort, resp. resolve, answer.

  * **Labels** (§16). `skT` is secret, with the usage `ttpU`; `sign_u` (the theory's `sign`, renamed
    by D72) has the role `recSig` (the user equation `check_getmsg(sign_u(m, sk), pk(sk)) = m`), so
    a signature reveals its message, and `convertpcs` has the role `mac` with a true predicate, so
    the TTP's `convertpcs(skT, ypcs)` is publishable even when it does not reduce. The builtin
    equation `verify(sign_u(x.1, x.2), x.1, pk(x.2)) = true` (the builtin's destructor over the
    renamed `sign_u`) and the user conversion `convertpcs(…)` are handled by `RenamedDest.lean`
    (D208, D209: `#tamarin_proof_invariant_dest`).
  * **The signature predicate** of `ttpU` (`TTPOK`): the TTP signed the answer of a section that
    reached its output: the abort answer `<<ct, pk1, pk2>, ysig>` of a stored
    `State_1111111112111(lock, ct, …)`, or a resolve answer `<convertpcs(skT, ypcs1), ysig2>`
    (`<ysig1, convertpcs(skT, ypcs2)>`) of a stored state of `Resolve2` (`Resolve1`), with the
    section's checks `checkpcs(…) = true` (and `check_getmsg(ysig1, pk1) = ct`).
  * **The restricted transition system** (`TamarinDyLean/ProtocolProofs/Restricted.lean`, D152) with `P` =
    `predicate_eq`: the `if` steps record their equations in the state facts.
-/
import Distribution.examples.sapic.fast.GJM_contract.contract.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted
import TamarinDyLean.ProtocolProofs.SapicLocks
import TamarinDyLean.ProtocolProofs.RenamedDest

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace Contract

#tamarin_proof_traces roles [("convertpcs", .mac)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the signature predicate -/

/-- The usage of the TTP's signing key. -/
def ttpU : Usage := { type := "GJMContractTTP", tag := "", data := none }

/-- **What the TTP signs with `k`**: the answer of an abort or resolve section that reached its
    output (its state before the output is stored), with the section's checks. -/
def TTPOK (k m : Bytes) (E : ExecTrace) : Prop :=
  (∃ l ct pk1 pk2 ysig, m = ⟪⟪ct, pk1, pk2⟫, ysig⟫ ∧ Stored E (Fact.State_1111111112111 l ct pk1 pk2 k ysig)) ∨
  (∃ l ypcs1 ysig2 ct pk1 pk2, m = ⟪convertpcs(k, ypcs1), ysig2⟫ ∧
    checkpcs(ct, pk1, pk2, pk(k), ypcs1) = true() ∧
    Stored E (Fact.State_11112111111112111 l k ypcs1 ysig2 ct pk1 pk2)) ∨
  (∃ ypcs2 ysig1 l ct pk1 pk2, m = ⟪ysig1, convertpcs(k, ypcs2)⟫ ∧ check_getmsg(ysig1, pk1) = ct ∧
    checkpcs(ct, pk2, pk1, pk(k), ypcs2) = true() ∧
    Stored E (Fact.State_1111212111111112111 k ypcs2 ysig1 l ct pk1 pk2))

theorem ttpOK_later {k m : Bytes} {E1 E2 : ExecTrace} (hle : E1 ≤ E2) (h : TTPOK k m E1) : TTPOK k m E2 := by
  rcases h with ⟨l, a, b, c, d, hm, hs⟩ | ⟨l, a, b, c, d, e, hm, hc, hs⟩ | ⟨a, b, l, c, d, e, hm, hg, hc, hs⟩
  · exact .inl ⟨l, a, b, c, d, hm, hs.later hle⟩
  · exact .inr (.inl ⟨l, a, b, c, d, e, hm, hc, hs.later hle⟩)
  · exact .inr (.inr ⟨a, b, l, c, d, e, hm, hg, hc, hs.later hle⟩)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k u m tr := u = ttpU ∧ TTPOK k m tr.erase
  commit _ := False
  hashPred _ _ := False
  macPred _ _ _ := True

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    exact ⟨h.1, ttpOK_later (Trace.erase.mono _ _ hle) h.2⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The TTP's signing key: secret, of usage `ttpU`. -/
def keyOf (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage ttpU tr

/-- An abort section: the key, and the received values (publishable). -/
def AbI (ct pk1 pk2 k ysig : Bytes) (tr : ProofTrace) : Prop :=
  keyOf k tr ∧ ct.Publishable tr ∧ pk1.Publishable tr ∧ pk2.Publishable tr ∧ ysig.Publishable tr

/-- A `Resolve2` section: the key and the received `ypcs1`, `ysig2`. -/
def R2I (k ypcs1 ysig2 : Bytes) (tr : ProofTrace) : Prop :=
  keyOf k tr ∧ ypcs1.Publishable tr ∧ ysig2.Publishable tr

/-- A `Resolve2` section after its check `checkpcs(ct, pk1, pk2, pk(skT), ypcs1) = true`. -/
def R2C (k ypcs1 ysig2 ct pk1 pk2 : Bytes) (tr : ProofTrace) : Prop :=
  R2I k ypcs1 ysig2 tr ∧ checkpcs(ct, pk1, pk2, pk(k), ypcs1) = true()

/-- A `Resolve1` section: the key and the received `ypcs2`, `ysig1`. -/
def R1I (k ypcs2 ysig1 : Bytes) (tr : ProofTrace) : Prop :=
  keyOf k tr ∧ ypcs2.Publishable tr ∧ ysig1.Publishable tr

/-- A `Resolve1` section after its check `check_getmsg(ysig1, pk1) = ct`. -/
def R1G (k ypcs2 ysig1 ct pk1 : Bytes) (tr : ProofTrace) : Prop :=
  R1I k ypcs2 ysig1 tr ∧ check_getmsg(ysig1, pk1) = ct

/-- A `Resolve1` section after its check `checkpcs(ct, pk2, pk1, pk(skT), ypcs2) = true`. -/
def R1C (k ypcs2 ysig1 ct pk1 pk2 : Bytes) (tr : ProofTrace) : Prop :=
  R1G k ypcs2 ysig1 ct pk1 tr ∧ checkpcs(ct, pk2, pk1, pk(k), ypcs2) = true()

/-- `WitnessAbort` after `in(signed)`. -/
def WA1 (signed k : Bytes) (tr : ProofTrace) : Prop := keyOf k tr ∧ signed.Publishable tr

/-- `WitnessAbort`'s `let`: the value `x = check_getmsg(signed, pk(skT))` to match. -/
def WAL (x signed k : Bytes) (tr : ProofTrace) : Prop := WA1 signed k tr ∧ x = check_getmsg(signed, pk(k))

/-- `WitnessAbort` after its `let`: the TTP signed `<<ct, pk(sk1), pk2>, signed2>`. -/
def WA2 (signed2 sk1 k ct pk2 : Bytes) (tr : ProofTrace) : Prop :=
  keyOf k tr ∧ TTPOK k ⟪⟪ct, pk(sk1), pk2⟫, signed2⟫ tr.erase

/-- `WitnessAbort` after its check `<ct, pk(sk1), pk2> = check_getmsg(signed2, pk(sk1))`. -/
def WA3 (signed2 sk1 k ct pk2 : Bytes) (tr : ProofTrace) : Prop :=
  WA2 signed2 sk1 k ct pk2 tr ∧ ⟪ct, pk(sk1), pk2⟫ = check_getmsg(signed2, pk(sk1))

/-- `WitnessResolved` after `in(<xsig, pk1, pk2>)`. -/
def WR1 (k xsig : Bytes) (tr : ProofTrace) : Prop := keyOf k tr ∧ xsig.Publishable tr

/-- `WitnessResolved`'s `let`: the value `x = check_getmsg(xsig, pk(skT))` to match. -/
def WRL (x k xsig : Bytes) (tr : ProofTrace) : Prop := WR1 k xsig tr ∧ x = check_getmsg(xsig, pk(k))

/-- `WitnessResolved` after its `let`: the TTP signed `<xsig1, xsig2>`. -/
def WR2 (k xsig1 xsig2 : Bytes) (tr : ProofTrace) : Prop := keyOf k tr ∧ TTPOK k ⟪xsig1, xsig2⟫ tr.erase

/-- `WitnessResolved` after its check `verify(xsig1, pk1, check_getmsg(xsig1, pk1)) = true`. -/
def WR3 (k xsig1 xsig2 pk1 : Bytes) (tr : ProofTrace) : Prop :=
  WR2 k xsig1 xsig2 tr ∧ verify(xsig1, pk1, check_getmsg(xsig1, pk1)) = true()

/-- `WitnessResolved` after its check `check_getmsg(xsig1, pk1) = check_getmsg(xsig2, pk2)`. -/
def WR4 (k xsig1 xsig2 pk1 pk2 : Bytes) (tr : ProofTrace) : Prop :=
  WR3 k xsig1 xsig2 pk1 tr ∧ check_getmsg(xsig1, pk1) = check_getmsg(xsig2, pk2)

section Later

variable {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
include hle

theorem pub_later {x : Bytes} (h : x.Publishable tr1) : x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h
theorem keyOf_later {k : Bytes} (h : keyOf k tr1) : keyOf k tr2 := lift3 hle h
theorem AbI_later {a b c k d : Bytes} (h : AbI a b c k d tr1) : AbI a b c k d tr2 :=
  ⟨keyOf_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2.1, pub_later hle h.2.2.2.2⟩
theorem R2I_later {k a b : Bytes} (h : R2I k a b tr1) : R2I k a b tr2 :=
  ⟨keyOf_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2⟩
theorem R2C_later {k a b c d e : Bytes} (h : R2C k a b c d e tr1) : R2C k a b c d e tr2 := ⟨R2I_later hle h.1, h.2⟩
theorem R1I_later {k a b : Bytes} (h : R1I k a b tr1) : R1I k a b tr2 :=
  ⟨keyOf_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2⟩
theorem R1G_later {k a b c d : Bytes} (h : R1G k a b c d tr1) : R1G k a b c d tr2 := ⟨R1I_later hle h.1, h.2⟩
theorem R1C_later {k a b c d e : Bytes} (h : R1C k a b c d e tr1) : R1C k a b c d e tr2 := ⟨R1G_later hle h.1, h.2⟩
theorem WA1_later {s k : Bytes} (h : WA1 s k tr1) : WA1 s k tr2 := ⟨keyOf_later hle h.1, pub_later hle h.2⟩
theorem WAL_later {x s k : Bytes} (h : WAL x s k tr1) : WAL x s k tr2 := ⟨WA1_later hle h.1, h.2⟩
theorem WA2_later {a b k c d : Bytes} (h : WA2 a b k c d tr1) : WA2 a b k c d tr2 :=
  ⟨keyOf_later hle h.1, ttpOK_later (Trace.erase.mono _ _ hle) h.2⟩
theorem WA3_later {a b k c d : Bytes} (h : WA3 a b k c d tr1) : WA3 a b k c d tr2 := ⟨WA2_later hle h.1, h.2⟩
theorem WR1_later {k x : Bytes} (h : WR1 k x tr1) : WR1 k x tr2 := ⟨keyOf_later hle h.1, pub_later hle h.2⟩
theorem WRL_later {y k x : Bytes} (h : WRL y k x tr1) : WRL y k x tr2 := ⟨WR1_later hle h.1, h.2⟩
theorem WR2_later {k a b : Bytes} (h : WR2 k a b tr1) : WR2 k a b tr2 :=
  ⟨keyOf_later hle h.1, ttpOK_later (Trace.erase.mono _ _ hle) h.2⟩
theorem WR3_later {k a b c : Bytes} (h : WR3 k a b c tr1) : WR3 k a b c tr2 := ⟨WR2_later hle h.1, h.2⟩
theorem WR4_later {k a b c d : Bytes} (h : WR4 k a b c d tr1) : WR4 k a b c d tr2 := ⟨WR3_later hle h.1, h.2⟩

end Later

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 a0 => keyOf a0 tr
    | .State_111 a0 => keyOf a0 tr
    | .Semistate_1111 a0 => keyOf a0 tr
    | .State_1111 a0 => keyOf a0 tr
    | .State_11111 a0 => keyOf a0 tr
    | .State_11112 a0 => keyOf a0 tr
    | .State_111111 a0 => keyOf a0 tr
    | .State_1111111 a0 a1 a2 a3 a4 => AbI a0 a1 a2 a3 a4 tr
    | .State_11111111 a0 a1 a2 a3 a4 => AbI a0 a1 a2 a3 a4 tr
    | .State_111111111 a0 a1 a2 a3 a4 a5 => AbI a1 a2 a3 a4 a5 tr
    | .State_1111111112 a0 a1 a2 a3 a4 a5 => AbI a1 a2 a3 a4 a5 tr
    | .State_11111111121 a0 a1 a2 a3 a4 a5 => AbI a1 a2 a3 a4 a5 tr
    | .State_111111111211 a0 a1 a2 a3 a4 a5 => AbI a1 a2 a3 a4 a5 tr
    | .State_1111111112111 a0 a1 a2 a3 a4 a5 => AbI a1 a2 a3 a4 a5 tr
    | .Semistate_111121 a0 => keyOf a0 tr
    | .State_111121 a0 => keyOf a0 tr
    | .State_1111211 a0 => keyOf a0 tr
    | .State_1111212 a0 => keyOf a0 tr
    | .State_11112111 a0 => keyOf a0 tr
    | .State_111121111 a0 a1 a2 a3 a4 a5 => R2I a0 a1 a2 tr
    | .State_1111211111 a0 a1 a2 a3 a4 a5 => R2I a0 a1 a2 tr
    | .State_11112111111 a0 a1 a2 a3 a4 a5 => R2I a0 a1 a2 tr
    | .State_111121111111 a0 a1 a2 a3 a4 a5 => R2C a0 a1 a2 a3 a4 a5 tr
    | .State_1111211111111 a0 a1 a2 a3 a4 a5 a6 => R2C a1 a2 a3 a4 a5 a6 tr
    | .State_11112111111112 a0 a1 a2 a3 a4 a5 a6 => R2C a1 a2 a3 a4 a5 a6 tr
    | .State_111121111111121 a0 a1 a2 a3 a4 a5 a6 => R2C a1 a2 a3 a4 a5 a6 tr
    | .State_1111211111111211 a0 a1 a2 a3 a4 a5 a6 => R2C a1 a2 a3 a4 a5 a6 tr
    | .State_11112111111112111 a0 a1 a2 a3 a4 a5 a6 => R2C a1 a2 a3 a4 a5 a6 tr
    | .Semistate_11112121 a0 => keyOf a0 tr
    | .State_11112121 a0 => keyOf a0 tr
    | .State_111121211 a0 => keyOf a0 tr
    | .State_111121212 a0 => keyOf a0 tr
    | .State_1111212111 a0 => keyOf a0 tr
    | .State_11112121111 a0 a1 a2 a3 a4 a5 => R1I a0 a1 a2 tr
    | .State_111121211111 a0 a1 a2 a3 a4 a5 => R1G a0 a1 a2 a3 a4 tr
    | .State_1111212111111 a0 a1 a2 a3 a4 a5 => R1G a0 a1 a2 a3 a4 tr
    | .State_11112121111111 a0 a1 a2 a3 a4 a5 => R1C a0 a1 a2 a3 a4 a5 tr
    | .State_111121211111111 a0 a1 a2 a3 a4 a5 a6 => R1C a0 a1 a2 a4 a5 a6 tr
    | .State_1111212111111112 a0 a1 a2 a3 a4 a5 a6 => R1C a0 a1 a2 a4 a5 a6 tr
    | .State_11112121111111121 a0 a1 a2 a3 a4 a5 a6 => R1C a0 a1 a2 a4 a5 a6 tr
    | .State_111121211111111211 a0 a1 a2 a3 a4 a5 a6 => R1C a0 a1 a2 a4 a5 a6 tr
    | .State_1111212111111112111 a0 a1 a2 a3 a4 a5 a6 => R1C a0 a1 a2 a4 a5 a6 tr
    | .Semistate_1111212121 a0 => keyOf a0 tr
    | .State_1111212121 a0 => keyOf a0 tr
    | .State_11112121211 a0 => keyOf a0 tr
    | .State_11112121212 a0 => keyOf a0 tr
    | .State_111121212111 a0 => keyOf a0 tr
    | .State_1111212121111 a0 a1 => WA1 a0 a1 tr
    | .Let_11112121211111 a0 a1 a2 => WAL a0 a1 a2 tr
    | .State_11112121211111 a0 a1 a2 a3 a4 a5 => WA2 a1 a2 a3 a4 a5 tr
    | .State_111121212111111 a0 a1 a2 a3 a4 a5 => WA3 a1 a2 a3 a4 a5 tr
    | .Semistate_111121212121 a0 => keyOf a0 tr
    | .State_111121212121 a0 => keyOf a0 tr
    | .State_1111212121211 a0 => keyOf a0 tr
    | .State_11112121212111 a0 a1 a2 a3 => WR1 a0 a1 tr
    | .Let_111121212121111 a0 a1 a2 a3 a4 => WRL a0 a1 a2 tr
    | .State_111121212121111 a0 a1 a2 a3 a4 a5 => WR2 a0 a2 a3 tr
    | .State_1111212121211111 a0 a1 a2 a3 a4 a5 => WR3 a0 a2 a3 a4 tr
    | .State_11112121212111111 a0 a1 a2 a3 a4 a5 => WR4 a0 a2 a3 a4 a5 tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_11 a0 => exact keyOf_later hle h
    | State_111 a0 => exact keyOf_later hle h
    | Semistate_1111 a0 => exact keyOf_later hle h
    | State_1111 a0 => exact keyOf_later hle h
    | State_11111 a0 => exact keyOf_later hle h
    | State_11112 a0 => exact keyOf_later hle h
    | State_111111 a0 => exact keyOf_later hle h
    | State_1111111 a0 a1 a2 a3 a4 => exact AbI_later hle h
    | State_11111111 a0 a1 a2 a3 a4 => exact AbI_later hle h
    | State_111111111 a0 a1 a2 a3 a4 a5 => exact AbI_later hle h
    | State_1111111112 a0 a1 a2 a3 a4 a5 => exact AbI_later hle h
    | State_11111111121 a0 a1 a2 a3 a4 a5 => exact AbI_later hle h
    | State_111111111211 a0 a1 a2 a3 a4 a5 => exact AbI_later hle h
    | State_1111111112111 a0 a1 a2 a3 a4 a5 => exact AbI_later hle h
    | Semistate_111121 a0 => exact keyOf_later hle h
    | State_111121 a0 => exact keyOf_later hle h
    | State_1111211 a0 => exact keyOf_later hle h
    | State_1111212 a0 => exact keyOf_later hle h
    | State_11112111 a0 => exact keyOf_later hle h
    | State_111121111 a0 a1 a2 a3 a4 a5 => exact R2I_later hle h
    | State_1111211111 a0 a1 a2 a3 a4 a5 => exact R2I_later hle h
    | State_11112111111 a0 a1 a2 a3 a4 a5 => exact R2I_later hle h
    | State_111121111111 a0 a1 a2 a3 a4 a5 => exact R2C_later hle h
    | State_1111211111111 a0 a1 a2 a3 a4 a5 a6 => exact R2C_later hle h
    | State_11112111111112 a0 a1 a2 a3 a4 a5 a6 => exact R2C_later hle h
    | State_111121111111121 a0 a1 a2 a3 a4 a5 a6 => exact R2C_later hle h
    | State_1111211111111211 a0 a1 a2 a3 a4 a5 a6 => exact R2C_later hle h
    | State_11112111111112111 a0 a1 a2 a3 a4 a5 a6 => exact R2C_later hle h
    | Semistate_11112121 a0 => exact keyOf_later hle h
    | State_11112121 a0 => exact keyOf_later hle h
    | State_111121211 a0 => exact keyOf_later hle h
    | State_111121212 a0 => exact keyOf_later hle h
    | State_1111212111 a0 => exact keyOf_later hle h
    | State_11112121111 a0 a1 a2 a3 a4 a5 => exact R1I_later hle h
    | State_111121211111 a0 a1 a2 a3 a4 a5 => exact R1G_later hle h
    | State_1111212111111 a0 a1 a2 a3 a4 a5 => exact R1G_later hle h
    | State_11112121111111 a0 a1 a2 a3 a4 a5 => exact R1C_later hle h
    | State_111121211111111 a0 a1 a2 a3 a4 a5 a6 => exact R1C_later hle h
    | State_1111212111111112 a0 a1 a2 a3 a4 a5 a6 => exact R1C_later hle h
    | State_11112121111111121 a0 a1 a2 a3 a4 a5 a6 => exact R1C_later hle h
    | State_111121211111111211 a0 a1 a2 a3 a4 a5 a6 => exact R1C_later hle h
    | State_1111212111111112111 a0 a1 a2 a3 a4 a5 a6 => exact R1C_later hle h
    | Semistate_1111212121 a0 => exact keyOf_later hle h
    | State_1111212121 a0 => exact keyOf_later hle h
    | State_11112121211 a0 => exact keyOf_later hle h
    | State_11112121212 a0 => exact keyOf_later hle h
    | State_111121212111 a0 => exact keyOf_later hle h
    | State_1111212121111 a0 a1 => exact WA1_later hle h
    | Let_11112121211111 a0 a1 a2 => exact WAL_later hle h
    | State_11112121211111 a0 a1 a2 a3 a4 a5 => exact WA2_later hle h
    | State_111121212111111 a0 a1 a2 a3 a4 a5 => exact WA3_later hle h
    | Semistate_111121212121 a0 => exact keyOf_later hle h
    | State_111121212121 a0 => exact keyOf_later hle h
    | State_1111212121211 a0 => exact keyOf_later hle h
    | State_11112121212111 a0 a1 a2 a3 => exact WR1_later hle h
    | Let_111121212121111 a0 a1 a2 a3 a4 => exact WRL_later hle h
    | State_111121212121111 a0 a1 a2 a3 a4 a5 => exact WR2_later hle h
    | State_1111212121211111 a0 a1 a2 a3 a4 a5 => exact WR3_later hle h
    | State_11112121212111111 a0 a1 a2 a3 a4 a5 => exact WR4_later hle h
    | _ => trivial

/-- The certificates: `AbortCert(ct)` for a TTP signature of `<<ct, pk(sk1), pk2>, signed2>` with
    `<ct, pk(sk1), pk2> = check_getmsg(signed2, pk(sk1))`; `ResolveCert(c)` for a TTP signature of
    `<xsig1, xsig2>` with `c = check_getmsg(xsig1, pk1)` and the witness's two checks. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AbortCert ct => ∃ k sk1 pk2 signed2, TTPOK k ⟪⟪ct, pk(sk1), pk2⟫, signed2⟫ tr.erase ∧
        ⟪ct, pk(sk1), pk2⟫ = check_getmsg(signed2, pk(sk1))
    | .ResolveCert c => ∃ k xsig1 xsig2 pk1 pk2, c = check_getmsg(xsig1, pk1) ∧
        TTPOK k ⟪xsig1, xsig2⟫ tr.erase ∧ verify(xsig1, pk1, check_getmsg(xsig1, pk1)) = true() ∧
        check_getmsg(xsig1, pk1) = check_getmsg(xsig2, pk2)
    | _ => True

-- the trace invariant, `KnownEqs (sig.keep keepD)` and the attacker-knowledge theorem (D208, D209)
#tamarin_proof_invariant_dest

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_dest


/-! ## Terms -/

theorem hsign (m k : Bytes) : sign_u(m, k) = node "sign_u" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem htrue : true() = node "true" [] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem sign_role : AppRoles.role "sign_u" = some .recSig := by decide
theorem conv_role : AppRoles.role "convertpcs" = some .mac := by decide
theorem pcs_generic : symGeneric "pcs" = true := by decide

/-- `app` builds a node, unless an equation rewrites at the root. -/
theorem app_cases (f : String) (args : List Bytes) :
    (Tamarin.app sig f args = node f args ∧ ∀ r ∈ sig.rules, r.rewrite? f args = none) ∨
      ∃ r ∈ sig.rules, r.rewrite? f args = some (Tamarin.app sig f args) := by
  unfold Tamarin.app
  have h1 : sig.multiset = false := rfl
  have h2 : sig.dh = false := rfl
  have h4 : sig.xor = false := rfl
  simp only [h1, h2, h4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl ⟨by simp [Semantics.Signature.acSym?, show sig.ac = [] from rfl], List.findSome?_eq_none_iff.1 hfs⟩
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

theorem sig_rules_eq : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "check_getmsg" [.app "sign_u" [.var 0, .var 1], .app "pk" [.var 1]], .var 0⟩,
    ⟨.app "checkpcs" [.var 0, .var 1, .app "pk" [.var 2], .var 3, .app "fakepcs" [.var 1, .var 2, .var 3, .var 0]],
      .app "true" []⟩,
    ⟨.app "checkpcs" [.var 0, .app "pk" [.var 1], .var 2, .var 3, .app "pcs" [.app "sign_u" [.var 0, .var 1], .var 2, .var 3]],
      .app "true" []⟩,
    ⟨.app "convertpcs" [.var 0, .app "pcs" [.app "sign_u" [.var 1, .var 2], .var 3, .app "pk" [.var 0]]],
      .app "sign_u" [.var 1, .var 2]⟩,
    ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "verify" [.app "sign_u" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩] := by
  with_unfolding_all rfl

/-- **What an application gives**: a node, or the result of one of the theory's equations. -/
theorem app_result (f : String) (args : List Bytes) :
    Tamarin.app sig f args = node f args ∨
    (f = "fst" ∧ ∃ x y, args = [node "pair" [x, y]] ∧ Tamarin.app sig f args = x) ∨
    (f = "snd" ∧ ∃ x y, args = [node "pair" [x, y]] ∧ Tamarin.app sig f args = y) ∨
    (f = "check_getmsg" ∧ ∃ m k, args = [node "sign_u" [m, k], node "pk" [k]] ∧ Tamarin.app sig f args = m) ∨
    (f = "checkpcs" ∧ Tamarin.app sig f args = node "true" [] ∧
      ((∃ xc xpk ysk zpk, args = [xc, xpk, node "pk" [ysk], zpk, node "fakepcs" [xpk, ysk, zpk, xc]]) ∨
       (∃ xc xsk ypk zpk, args = [xc, node "pk" [xsk], ypk, zpk, node "pcs" [node "sign_u" [xc, xsk], ypk, zpk]]))) ∨
    (f = "convertpcs" ∧ ∃ zsk xc xsk ypk, args = [zsk, node "pcs" [node "sign_u" [xc, xsk], ypk, node "pk" [zsk]]] ∧
      Tamarin.app sig f args = node "sign_u" [xc, xsk]) ∨
    (f = "verify" ∧ Tamarin.app sig f args = node "true" [] ∧
      ∃ x1 x2, args = [node "sign_u" [x1, x2], x1, node "pk" [x2]]) := by
  rcases app_cases f args with ⟨he, -⟩ | ⟨r, hr, hrw⟩
  · exact .inl he
  right
  rw [sig_rules_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨rfl, s, rfl, hres⟩ := rewrite_sound hrw <;> simp only [instEquationTerms, instEquationTerm] at hres
  · exact .inl ⟨rfl, _, _, rfl, hres⟩
  · exact .inr (.inl ⟨rfl, _, _, rfl, hres⟩)
  · exact .inr (.inr (.inl ⟨rfl, _, _, rfl, hres⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, hres, .inl ⟨_, _, _, _, rfl⟩⟩)))
  · exact .inr (.inr (.inr (.inl ⟨rfl, hres, .inr ⟨_, _, _, _, rfl⟩⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, _, _, _, _, rfl, hres⟩))))
  · exact .inl ⟨rfl, _, _, rfl, hres⟩
  · exact .inr (.inl ⟨rfl, _, _, rfl, hres⟩)
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, hres, _, _, rfl⟩))))

/-- `check_getmsg(a, b)`: a stuck node, or the message of a signature `a = sign_u(m, k)` with
    `b = pk(k)`. -/
theorem getmsg_cases (a b : Bytes) :
    check_getmsg(a, b) = node "check_getmsg" [a, b] ∨
    ∃ m k, a = node "sign_u" [m, k] ∧ b = node "pk" [k] ∧ check_getmsg(a, b) = m := by
  rcases app_result "check_getmsg" [a, b] with he | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, m, k, he, hr⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact .inl he
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · simp only [List.cons.injEq, and_true] at he
    exact .inr ⟨m, k, he.1, he.2, hr⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)

/-- `convertpcs(z, p)`: a stuck node, or the converted signature of `p = pcs(sign_u(xc, xsk), ypk, pk(z))`. -/
theorem conv_cases (z p : Bytes) :
    convertpcs(z, p) = node "convertpcs" [z, p] ∨
    ∃ xc xsk ypk, p = node "pcs" [node "sign_u" [xc, xsk], ypk, node "pk" [z]] ∧
      convertpcs(z, p) = node "sign_u" [xc, xsk] := by
  rcases app_result "convertpcs" [z, p] with he | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, zsk, xc, xsk, ypk, he, hr⟩ | ⟨hf, -⟩
  · exact .inl he
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inr ⟨xc, xsk, ypk, rfl, hr⟩
  · exact absurd hf (by decide)

/-- **A successful `checkpcs`**: of a fake private contract signature, or of a real one. -/
theorem checkpcs_true {a1 a2 a3 a4 a5 : Bytes} (h : checkpcs(a1, a2, a3, a4, a5) = true()) :
    (∃ ysk, a3 = node "pk" [ysk] ∧ a5 = node "fakepcs" [a2, ysk, a4, a1]) ∨
    (∃ xsk, a2 = node "pk" [xsk] ∧ a5 = node "pcs" [node "sign_u" [a1, xsk], a3, a4]) := by
  rw [htrue] at h
  rcases app_result "checkpcs" [a1, a2, a3, a4, a5] with he | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, -, hc⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · rw [he] at h; exact absurd (node_inj h).1 (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · rcases hc with ⟨xc, xpk, ysk, zpk, he⟩ | ⟨xc, xsk, ypk, zpk, he⟩
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
      exact .inl ⟨ysk, rfl, rfl⟩
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
      exact .inr ⟨xsk, rfl, rfl⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)

/-- **A successful `verify`** (the builtin's equation over `sign_u`). -/
theorem verify_true {a b c : Bytes} (h : verify(a, b, c) = true()) :
    ∃ x2, a = node "sign_u" [b, x2] ∧ c = node "pk" [x2] := by
  rw [htrue] at h
  rcases app_result "verify" [a, b, c] with he | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, -, x1, x2, he⟩
  · rw [he] at h; exact absurd (node_inj h).1 (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨x2, rfl, rfl⟩

/-! ## Labels of the TTP's signatures and conversions -/

theorem secret_not_pub {b : Bytes} {tr : ProofTrace} (hl : b.label tr = Label.secret) (hp : b.Publishable tr) :
    False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hl] at hc
  exact hc

theorem key_usage {k : Bytes} {tr : ProofTrace} (hk : keyOf k tr) : k.usage tr = ttpU := by
  rcases hk.2.2 with h | h
  · exact h
  · have hc := corrupt_of_canFlow h
    rw [hk.2.1] at hc
    exact hc.elim

/-- The TTP's signature of a publishable message that its predicate covers is publishable. -/
theorem sign_pub {k m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : keyOf k tr)
    (hp : TTPOK k m tr.erase) : (sign_u(m, k)).Publishable tr := by
  rw [hsign]
  exact recSig_publishable sign_role (by decide) hm hk.1 (.inl ⟨key_usage hk, hp⟩)

/-- A publishable signature under the TTP's key is covered by its predicate. -/
theorem sign_inv {k m : Bytes} {tr : ProofTrace} (hk : keyOf k tr) (h : (node "sign_u" [m, k]).Publishable tr) :
    TTPOK k m tr.erase := by
  rcases (recSig_inv sign_role (by decide) h).2 with hp | hp
  · exact hp.2
  · exact (secret_not_pub hk.2.1 hp).elim

/-- The TTP's conversion of a publishable value is publishable: the converted signature (an argument
    of the generic `pcs`), or a stuck `convertpcs` node (role `mac`, public). -/
theorem conv_pub {k p : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hp : p.Publishable tr) :
    (convertpcs(k, p)).Publishable tr := by
  rcases conv_cases k p with he | ⟨xc, xsk, ypk, rfl, he⟩
  · rw [he]
    have hsh : shape "convertpcs" [k, p] = .mac k p := by rw [shape_role conv_role (by decide)]; rfl
    refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hk
      · exact hp.1
    · rw [hsh]; exact .inl trivial
    · rw [node_label]
      have : labelRule tr "convertpcs" [k, p] (·.label tr) = Label.pub := by
        unfold labelRule
        rw [hsh]
        simp [destructors]
      rw [this]
      exact Label.canFlow_refl _ _
  · rw [he]
    exact generic_args_pub pcs_generic hp _ (by simp)

theorem pub2 {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (⟪a, b⟫ : Bytes).Publishable tr :=
  tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨ha, hb⟩)

theorem pub3 {a b c : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) (hc : c.Publishable tr) :
    (⟪a, b, c⟫ : Bytes).Publishable tr :=
  tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨ha, hb, hc⟩)

/-- **The signature in a witness's `let`**: if `check_getmsg(s, pk(k))` is a pair `<a, b>`, then
    `s = sign_u(<a, b>, k)`. -/
theorem getmsg_pair {s k a b : Bytes} (h : ⟪a, b⟫ = check_getmsg(s, pk(k))) : s = node "sign_u" [⟪a, b⟫, k] := by
  rcases getmsg_cases s pk(k) with he | ⟨m, k', rfl, hk, hm⟩
  · rw [he, hpair] at h; exact absurd (node_inj h).1 (by decide)
  · rw [hpk] at hk
    obtain ⟨-, hk⟩ := node_inj hk
    simp only [List.cons.injEq, and_true] at hk
    subst hk
    rw [hm] at h
    rw [h]


end Contract
