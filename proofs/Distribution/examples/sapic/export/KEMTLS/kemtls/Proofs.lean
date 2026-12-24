/-
  Design document §14 item 31 (D99, D219, D220): `auth` of `examples/sapic/export/KEMTLS/kemtls.spthy`
  (KEMTLS, TLS 1.3 with key encapsulation instead of signatures), on Tamarin's translation of the
  processes (81 rules), with Bob DyLean's methodology, without hypotheses.

  The equations: `kemdec(kemenc(m, kempk(sk)), sk) = m` and `getcert(cert(m)) = m` with a private `cert`
  are handled by `TamarinDyLean/ProtocolProofs/KemEqs.lean` (D219, D220):
  * `kemenc` has the role `mac`: an encapsulation is public, and its invariant asks the MAC predicate
    of `(x, kempk(k))` or a publishable `x`; the MAC predicate of an encapsulation says that `x`'s
    label flows to `k`'s (`KemFlow`). `kempk` has the role `kdf` with the public label: public keys
    are public;
  * `cert` has no role (the proof's `AppRoles` takes away the role `transp` that its equation gives),
    so `cert(m)` has the protocol's label `certL`: corrupt iff `m = kempk(k)` for a server's key `k`
    (a stored `State_1211(k)`, the state after `new ~skS`), and `kempk(k)` is public (`PrivTFlow`).

  Labels: the server keys `~skS` and the client's KEM secret `sss` have the label `kL`, corrupt once
  `Compromise()` is logged; every other value is publishable (the first handshake keys and the
  encryptions under them need no secrecy: `sdec`'s plaintexts are all publishable, as the encryption
  predicate says). The client's `pks = getcert(certpk)` comes from a publishable `cert(pks)`, so
  `pks = kempk(skS)` for a server key (`SrvPk`), and `kemenc(sss, pks)` is honest. `hmac` has the role
  `mac`; its predicate says that a key `hkdfexp(MS, 'sfinished', 'null')` MACs a transcript
  `htrans(…)` only after `AcceptS()`.

  `auth`: the client's check `SF = hmac(fks, CHCKC)` (`predicate_eq`) with a publishable `SF`: either
  the MAC predicate holds, and `AcceptS()` was logged before, or `fks` is publishable, then so is
  `sss` (`fks` is built from `sss` by generic symbols), whose label `kL` is corrupt: `Compromise()`
  was logged. Tamarin's other lemmas `false_secserv` and `PFS_client` use `KU` and are not translated
  (D15).
-/
import Distribution.examples.sapic.export.KEMTLS.kemtls.Theory
import Distribution.examples.sapic.export.KEMTLS.Shared.SapicKemKit
import TamarinDyLean.ProtocolProofs.KemEqs
import TamarinDyLean.ProtocolProofs.RenamedDest
import TamarinDyLean.ProtocolProofs.Restricted

open DY Tamarin Tamarin.SapicBig Tamarin.SapicKem
open Tamarin.Notation

namespace KEMTLS

#combine +toplevel into ProofTrace from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- The roles (D219, D220): `kemenc` and `hmac` are MACs, `kempk` a key derivation (with the public
    label), and the private `cert` has none (its label is `privLabel`). -/
instance : Tamarin.AppRoles :=
  { role := fun f => if f = "cert" then none else
      Tamarin.rolesWith sig [("kemenc", .mac), ("hmac", .mac), ("kempk", .kdf)] f,
    priv := Tamarin.privOf sig }

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- An action is logged in the trace. -/
def Logged (a : Action) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user a)

theorem Logged.later {a : Action} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : Logged a tr1) : Logged a tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- `k` is a server's key: the state `State_1211(k)` after `new ~skS` is stored. -/
def SrvKey (k : Bytes) (tr : ExecTrace) : Prop :=
  ∃ i, (tr.at? i : Option (StE Fact)) = some ⟨LFact.user (Fact.State_1211 k)⟩

theorem SrvKey.later {k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : SrvKey k tr1) : SrvKey k tr2 := by
  obtain ⟨i, hi⟩ := h
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, this⟩

/-- The label of the server keys and of the client's KEM secrets: corrupt once `Compromise()` is logged. -/
def kL : Label where
  IsCorrupt tr := Logged Action.Compromise tr
  isCorrupt_mono _ _ hle h := h.later hle

/-- The label of a certificate `cert(m)`: corrupt iff `m = kempk(k)` for a server's key `k` (D220). -/
def certL : List Bytes → Label
  | [m] => { IsCorrupt := fun tr => ∃ k, m = node "kempk" [k] ∧ SrvKey k tr,
             isCorrupt_mono := fun _ _ hle ⟨k, hm, hk⟩ => ⟨k, hm, hk.later hle⟩ }
  | _ => Label.secret

/-- The MAC predicate of an encapsulation `kemenc(x, kempk(k))`: `x`'s label flows to `k`'s (D219). -/
def KemOK [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (x m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ k, m = node "kempk" [k] → k.WellFormed tr ∧ (x.label tr).CanFlow (k.label tr) tr.erase

/-- The MAC predicate of `hmac`: a key `hkdfexp(MS, 'sfinished', 'null')` MACs a transcript `htrans(z)` only
    after `AcceptS()`. -/
def HmacOK (x m : Bytes) (tr : ExecTrace) : Prop :=
  ∀ ms z, x = node "hkdfexp" [ms, pub "sfinished", pub "null"] → m = node "htrans" [z] →
    Logged Action.AcceptS tr

instance preds : AppPreds where
  encPred _ _ _ := True
  encPredK _ _ m tr := (m.label tr).CanFlow Label.pub tr.erase
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False
  macPred x m tr := KemOK x m tr ∧ HmacOK x m tr.erase
  kdfLabel _ _ := Label.pub
  privLabel f args := if f = "cert" then certL args else Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ x m tr1 tr2 hx _ hle h
    have he := Trace.erase.mono _ _ hle
    refine ⟨fun k hk => ?_, fun ms z h1 h2 => (h.2 ms z h1 h2).later he⟩
    obtain ⟨hkw, hfl⟩ := h.1 k hk
    refine ⟨Bytes.WellFormed.mono k tr1 tr2 hle hkw, ?_⟩
    rw [← Bytes.label.mono x tr1 tr2 hle hx, ← Bytes.label.mono k tr1 tr2 hle hkw]
    exact Label.CanFlow.mono _ _ _ _ he hfl
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ hm hle h
    change (Bytes.label m tr1).CanFlow Label.pub tr1.erase at h
    change (Bytes.label m tr2).CanFlow Label.pub tr2.erase
    rw [← Bytes.label.mono m tr1 tr2 hle hm]
    exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ hle) h)

#tamarin_proof_bytes

/-! ## The equations keep publishability (D219, D220) -/

theorem kemenc_role : AppRoles.role "kemenc" = some .mac := by decide
theorem hmac_role : AppRoles.role "hmac" = some .mac := by decide
theorem kempk_role : AppRoles.role "kempk" = some .kdf := by decide
theorem cert_role : AppRoles.role "cert" = none := by decide
theorem cert_priv : AppRoles.priv "cert" = true := by decide

/-- A public key `kempk(k)` is publishable. -/
theorem kempk_pub {k : Bytes} {tr : ProofTrace} (h : k.Invariant tr) : (node "kempk" [k]).Publishable tr := by
  refine ⟨(node_Invariant_kdf kempk_role (by decide) _ _).2 (by simpa using h), ?_⟩
  rw [node_label_kdf kempk_role (by decide)]
  show (Label.pub.join _).CanFlow Label.pub _
  rw [Label.pub_join]
  exact Label.canFlow_refl _ _

theorem kemKeys : sig.rules.all (fun r => r.kemKey?.all (· == "kempk")) = true := by decide
theorem privTs : sig.rules.all (fun r => r.privT?.all (· == "cert")) = true := by decide

/-- The MAC predicate of an encapsulation lets its plaintext's label flow to the key's (D219). -/
theorem kem_flow : ∀ r ∈ sig.rules, ∀ K, r.kemKey? = some K → KemFlow K := by
  intro r hr K hK
  have := List.all_eq_true.1 kemKeys r hr
  rw [hK] at this
  simp only [Option.all_some, beq_iff_eq] at this
  subst this
  intro tr x k hm
  exact (hm.1 k rfl).2

/-- A corrupt certificate `cert(m)` has a public key `m = kempk(k)` (D220). -/
theorem privT_flow : ∀ r ∈ sig.rules, ∀ c, r.privT? = some c → PrivTFlow c := by
  intro r hr c hc
  have := List.all_eq_true.1 privTs r hr
  rw [hc] at this
  simp only [Option.all_some, beq_iff_eq] at this
  subst this
  intro tr x hx hl
  have hc := hl tr.erase (Trace.le_refl _) (Label.isCorrupt_pub _)
  simp only [AppPreds.privLabel, ↓reduceIte, certL] at hc
  obtain ⟨k, rfl, -⟩ := hc
  exact kempk_pub (((node_Invariant_kdf kempk_role (by decide) _ _).1 hx) k (by simp))


/-! ## Invariants of facts and actions -/

/-- A key with the label `kL`: a server's key `~skS`, or the client's KEM secret `sss`. -/
structure KK (k : Bytes) (tr : ProofTrace) : Prop where
  inv : k.Invariant tr
  lab : k.label tr = kL

theorem KK.later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : KK k tr1) : KK k tr2 :=
  ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩

/-- The client's `pks`: `kempk(k)` for a key `k` with the label `kL` (a server's key). -/
def SrvPk (p : Bytes) (tr : ProofTrace) : Prop := ∃ k, p = node "kempk" [k] ∧ KK k tr

theorem SrvPk.later {p : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : SrvPk p tr1) : SrvPk p tr2 :=
  let ⟨k, hp, hk⟩ := h; ⟨k, hp, hk.later hle⟩

/-- A pair whose first component is publishable (a received message with the key that decrypts it). -/
def FstPub (t : Bytes) (tr : ProofTrace) : Prop := ∃ a b, t = ⟪a, b⟫ ∧ a.Publishable tr

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h

theorem inv_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Invariant tr1) :
    x.Invariant tr2 := Bytes.Invariant.mono_fast _ _ _ hle h

theorem FstPub.later {t : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : FstPub t tr1) : FstPub t tr2 :=
  let ⟨a, b, ht, ha⟩ := h; ⟨a, b, ht, pub_later hle ha⟩

/-- What the client knows after its check of `SF`: `AcceptS()` or `Compromise()` was logged. -/
def AuthOK (tr : ProofTrace) : Prop := Logged Action.AcceptS tr.erase ∨ Logged Action.Compromise tr.erase

theorem AuthOK.later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : AuthOK tr1) : AuthOK tr2 :=
  h.imp (Logged.later (Trace.erase.mono _ _ hle)) (Logged.later (Trace.erase.mono _ _ hle))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_ => True
    | .Semistate_1 => True
    | .State_1 => True
    | .State_11 => True
    | .State_12 => True
    | .State_111 => True
    | .State_1111 => True
    | .State_11111 => True
    | .State_111111 v_ske_1 => v_ske_1.Publishable tr
    | .State_1111111 v_rc_1 v_ske_1 => v_rc_1.Publishable tr ∧ v_ske_1.Publishable tr
    | .State_11111111 v_rc_1 v_ske_1 => v_rc_1.Publishable tr ∧ v_ske_1.Publishable tr
    | .State_111111111 v_cte_1 v_rc_1 v_rs_1 v_ske_1 => v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_ske_1.Publishable tr
    | .State_1111111111 v_cte_1 v_rc_1 v_rs_1 v_ske_1 => v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_ske_1.Publishable tr
    | .Let_11111111111 t0 v_cte_1 v_rc_1 v_rs_1 v_ske_1 => t0.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_ske_1.Publishable tr
    | .Let_111111111101 v_m_3 v_cte_1 v_rc_1 v_rs_1 v_ske_1 => v_m_3.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_ske_1.Publishable tr
    | .State_11111111111 v_cte_1 v_rc_1 v_rs_1 v_ske_1 v_sse_1 => v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .State_111111111111 v_cte_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .Let_1111111111111 t0 v_cte_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => FstPub t0 tr ∧ v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .Let_11111111111101 v_x_3 v_cte_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_x_3.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .State_1111111111111 v_cte_1 v_decservercert_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .Let_11111111111111 v_decservercert_1 v_cte_1 v_decservercert_1_2 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_decservercert_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1_2.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .State_11111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .Let_111111111111111 v_certpk_1 v_certpk_1_2 v_cte_1 v_decservercert_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_certpk_1.Publishable tr ∧ v_certpk_1_2.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .Let_1111111111111101 v_m_3 v_certpk_1 v_cte_1 v_decservercert_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => SrvPk v_m_3 tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .State_111111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr
    | .State_1111111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 v_sss_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_11111111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 v_sss_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_111111111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_ske_1 v_sse_1 v_sss_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_1111111111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .Let_11111111111111111111 t0 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => FstPub t0 tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .Let_111111111111111111101 v_x_3 v_certpk_1 v_cte_1 v_decservercert_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_x_3.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_11111111111111111111 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .Let_111111111111111111111 v_decserverfin_1 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1_2 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_decserverfin_1.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1_2.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_111111111111111111111 v_SF_1 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_SF_1.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_1111111111111111111111 v_SF_1 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_SF_1.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr ∧ AuthOK tr
    | .State_1111111111111111111112 v_SF_1 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_SF_1.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr
    | .State_11111111111111111111111 v_SF_1 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_SF_1.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr ∧ AuthOK tr
    | .State_111111111111111111111111 v_SF_1 v_certpk_1 v_cte_1 v_decservercert_1 v_decserverfin_1 v_pks_1 v_rc_1 v_rs_1 v_servercert_1 v_serverfin_1 v_ske_1 v_sse_1 v_sss_1 => v_SF_1.Publishable tr ∧ v_certpk_1.Publishable tr ∧ v_cte_1.Publishable tr ∧ v_decservercert_1.Publishable tr ∧ v_decserverfin_1.Publishable tr ∧ SrvPk v_pks_1 tr ∧ v_rc_1.Publishable tr ∧ v_rs_1.Publishable tr ∧ v_servercert_1.Publishable tr ∧ v_serverfin_1.Publishable tr ∧ v_ske_1.Publishable tr ∧ v_sse_1.Publishable tr ∧ KK v_sss_1 tr ∧ AuthOK tr
    | .Semistate_121 => True
    | .State_121 => True
    | .State_1211 v_skS_1 => KK v_skS_1 tr
    | .Semistate_12111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_12111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_121111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_121112 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_1211111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .Semistate_12111111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_12111111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_121111111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_1211111111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_12111111111 v_skS_1 v_pke_2 v_rc_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr
    | .State_121111111111 v_skS_1 v_pke_2 v_rc_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_1211111111111 v_skS_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_12111111111111 v_skS_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_121111111111111 v_skS_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_1211111111111111 v_skS_1 v_clientkem_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .Let_12111111111111111 t0 v_skS_1 v_clientkem_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => FstPub t0 tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .Let_121111111111111101 v_x_3 v_skS_1 v_clientkem_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => v_x_3.Publishable tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_12111111111111111 v_skS_1 v_clientkem_1 v_decclientkem_1 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .Let_121111111111111111 v_decclientkem_1 v_skS_1 v_clientkem_1 v_decclientkem_1_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => v_decclientkem_1.Publishable tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_121111111111111111 v_skS_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .Let_1211111111111111111 t0 v_skS_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => FstPub t0 tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .Let_12111111111111111101 v_m_3 v_skS_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 => v_m_3.Invariant tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr
    | .State_1211111111111111111 v_skS_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_12111111111111111111 v_skS_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_121111111111111111111 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .Let_1211111111111111111111 t0 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => FstPub t0 tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .Let_12111111111111111111101 v_x_3 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => v_x_3.Publishable tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_1211111111111111111111 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .Let_12111111111111111111111 v_decclientfin_1 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1_2 v_decclientkem_1 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => v_decclientfin_1.Publishable tr ∧ KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1_2.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_12111111111111111111111 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1 v_decclientkem_1 v_CF_2 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_CF_2.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_121111111111111111111111 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1 v_decclientkem_1 v_CF_2 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_CF_2.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_121111111111111111111112 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1 v_decclientkem_1 v_CF_2 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_CF_2.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr
    | .State_1211111111111111111111111 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1 v_decclientkem_1 v_CF_2 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_CF_2.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr ∧ Logged Action.AcceptS tr.erase
    | .State_12111111111111111111111111 v_skS_1 v_clientfin_1 v_clientkem_1 v_decclientfin_1 v_decclientkem_1 v_CF_2 v_cts_2 v_pke_2 v_rc_2 v_rs_2 v_sse_2 v_sss_2 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ v_clientfin_1.Publishable tr ∧ v_clientkem_1.Publishable tr ∧ v_decclientfin_1.Publishable tr ∧ v_decclientkem_1.Publishable tr ∧ v_CF_2.Publishable tr ∧ v_cts_2.Publishable tr ∧ v_pke_2.Publishable tr ∧ v_rc_2.Publishable tr ∧ v_rs_2.Publishable tr ∧ v_sse_2.Publishable tr ∧ v_sss_2.Invariant tr ∧ Logged Action.AcceptS tr.erase
    | .State_1211121 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase
    | .State_12111211 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ Logged Action.Compromise tr.erase
    | .State_121112111 v_skS_1 => KK v_skS_1 tr ∧ SrvKey v_skS_1 tr.erase ∧ Logged Action.Compromise tr.erase
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f <;> split_hyps <;> split_conj <;>
      first
      | exact pub_later hle (by with_reducible assumption)
      | exact inv_later hle (by with_reducible assumption)
      | exact KK.later hle (by with_reducible assumption)
      | exact SrvPk.later hle (by with_reducible assumption)
      | exact FstPub.later hle (by with_reducible assumption)
      | exact SrvKey.later he (by with_reducible assumption)
      | exact Logged.later he (by with_reducible assumption)
      | exact AuthOK.later hle (by with_reducible assumption)

/-- `AcceptP()`: `AcceptS()` or `Compromise()` was logged before. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AcceptP => AuthOK tr
    | _ => True

#tamarin_proof_invariant_kem

#tamarin_proof_kit_dest

/-! ## Messages -/

theorem fs_kempk (a : Bytes) : kempk(a) = node "kempk" [a] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem fs_kemenc (a b : Bytes) : kemenc(a, b) = node "kemenc" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem fs_cert (a : Bytes) : cert(a) = node "cert" [a] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem fs_hmac (a b : Bytes) : hmac(a, b) = node "hmac" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem fs_senc (a b : Bytes) : senc(a, b) = node "senc" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem fs_hkdfexp (a b c : Bytes) : hkdfexp(a, b, c) = node "hkdfexp" [a, b, c] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem fs_htrans (a : Bytes) : htrans(a) = node "htrans" [a] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple2_pub {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_pub h (by simp) a (by simp), tuple_args_pub h (by simp) b (by simp)⟩

theorem tuple3_pub {a b c : Bytes} {tr : ProofTrace} (h : (⟪a, b, c⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr :=
  ⟨tuple_args_pub h (by simp) a (by simp), tuple_args_pub h (by simp) b (by simp),
   tuple_args_pub h (by simp) c (by simp)⟩

theorem tuple2_inj {a b a' b' : Bytes} (h : ⟪a, b⟫ = ⟪a', b'⟫) : a = a' ∧ b = b' := by
  have := Tamarin.tuple_inj_of_free pair_free (by simp) h
  simpa using this

theorem inv_of_pub {x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : x.Invariant tr := h.1

/-- A generic symbol (`hkdfexp`, `hkdfext`, `htrans`) of publishable arguments is publishable. -/
theorem genPub {f : String} (hg : symGeneric f = true) (hf : TamarinDyLean.freeSym sig f = true) {args : List Bytes}
    {tr : ProofTrace} (h : ∀ a ∈ args, a.Publishable tr) : (app sig f args).Publishable tr := by
  rw [TamarinDyLean.app_of_freeSym sig hf]; exact generic_node_pub hg h

/-- A generic symbol of invariant arguments is invariant. -/
theorem genInv {f : String} (hg : symGeneric f = true) (hf : TamarinDyLean.freeSym sig f = true) {args : List Bytes}
    {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (app sig f args).Invariant tr := by
  rw [TamarinDyLean.app_of_freeSym sig hf]
  exact (node_Invariant _ _ _).2 ⟨h, by rw [shape_generic hg]; trivial⟩

/-- The arguments of a publishable generic symbol are publishable. -/
theorem genArg {f : String} (hg : symGeneric f = true) (hf : TamarinDyLean.freeSym sig f = true) {args : List Bytes}
    {tr : ProofTrace} (h : (app sig f args).Publishable tr) {a : Bytes} (ha : a ∈ args) : a.Publishable tr := by
  rw [TamarinDyLean.app_of_freeSym sig hf] at h; exact generic_args_pub hg h a ha

theorem pub_of_fresh {x : Bytes} {tr : ProofTrace} {u : Usage}
    (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage u tr) : x.Publishable tr :=
  ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem KK.ofFresh {k : Bytes} {tr : ProofTrace} {u : Usage}
    (h : k.Invariant tr ∧ k.label tr = kL ∧ k.HasUsage u tr) : KK k tr := ⟨h.1, h.2.1⟩

/-- A key with the label `kL` is publishable once `Compromise()` is logged. -/
theorem KK.pubC {k : Bytes} {tr : ProofTrace} (h : KK k tr) (hl : Logged Action.Compromise tr.erase) :
    k.Publishable tr :=
  ⟨h.inv, by rw [h.lab]; intro trL hL _; exact hl.later hL⟩

/-- A publishable key with the label `kL`: `Compromise()` was logged. -/
theorem KK.auth {k : Bytes} {tr : ProofTrace} (h : KK k tr) (hp : k.Publishable tr) : AuthOK tr := by
  have := hp.2 tr.erase (Trace.le_refl _) (Label.isCorrupt_pub _)
  rw [h.lab] at this
  exact .inr this

theorem AuthOK.ofS {tr : ProofTrace} (h : Logged Action.AcceptS tr.erase) : AuthOK tr := .inl h

theorem kempkPub {k : Bytes} {tr : ProofTrace} (h : k.Invariant tr) : (kempk(k)).Publishable tr := by
  rw [fs_kempk]; exact kempk_pub h

theorem SrvPk.pub {p : Bytes} {tr : ProofTrace} (h : SrvPk p tr) : p.Publishable tr := by
  obtain ⟨k, rfl, hk⟩ := h; exact kempk_pub hk.inv

theorem FstPub.of_pub {a b : Bytes} {tr : ProofTrace} (h : a.Publishable tr) : FstPub ⟪a, b⟫ tr := ⟨a, b, rfl, h⟩

/-- An encapsulation of a publishable value. -/
theorem kemencPubX {x p : Bytes} {tr : ProofTrace} (hx : x.Publishable tr) (hp : p.Invariant tr) :
    (kemenc(x, p)).Publishable tr := by
  rw [fs_kemenc]; exact mac_publishable kemenc_role (by decide) hx.1 hp (.inr hx)

/-- **The client's encapsulation** `kemenc(sss, pks)` of its secret under a server's key (D219). -/
theorem kemencHonest {s p : Bytes} {tr : ProofTrace} (hs : KK s tr) (hp : SrvPk p tr) :
    (kemenc(s, p)).Publishable tr := by
  obtain ⟨k, rfl, hk⟩ := hp
  rw [fs_kemenc]
  refine mac_publishable kemenc_role (by decide) hs.inv (kempk_pub hk.inv).1
    (.inl ⟨fun k' he => ?_, fun ms z _ he => absurd (node_inj he).1 (by decide)⟩)
  have := (node_inj he).2
  simp only [List.cons.injEq, and_true] at this
  subst this
  exact ⟨Bytes.wellFormed_of_invariant _ _ hk.inv, by rw [hs.lab, hk.lab]; exact Label.canFlow_refl _ _⟩

/-- **Decapsulation** with a publishable key (the client's `kemdec(cte, ske)`). -/
theorem kemDecT {m k : Bytes} {tr : ProofTrace} (h : (⟪kemenc(m, kempk(k)), k⟫).Publishable tr) :
    m.Publishable tr := by
  obtain ⟨h1, h2⟩ := tuple2_pub h
  rw [fs_kemenc, fs_kempk] at h1
  exact kem_dec_pub kemenc_role (by decide) (fun _ _ k hm => (hm.1 k rfl).2) h1 h2

/-- The plaintext of a received encapsulation is invariant (the server's `kemdec(cts, ~skS)`). -/
theorem fstPub_kem {m k : Bytes} {tr : ProofTrace} (h : FstPub ⟪kemenc(m, kempk(k)), k⟫ tr) : m.Invariant tr := by
  obtain ⟨a, b, he, ha⟩ := h
  obtain ⟨rfl, -⟩ := tuple2_inj he
  rw [fs_kemenc] at ha
  exact ((node_Invariant _ _ _).1 ha.1).1 m (by simp)

/-- An encryption of a publishable message. -/
theorem sencPub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Invariant tr) :
    (senc(m, k)).Publishable tr := by
  rw [fs_senc]; exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, hm.2⟩)

/-- **The plaintext of a publishable encryption is publishable** (the encryption predicate). -/
theorem sencPlain {x k : Bytes} {tr : ProofTrace} (h : (senc(x, k)).Publishable tr) : x.Publishable tr := by
  rw [fs_senc] at h
  obtain ⟨hx, h'⟩ := senc_inv h
  rcases h' with ⟨-, hp⟩ | ⟨hp, -⟩
  · exact ⟨hx, hp⟩
  · exact hp

theorem fstPub_senc {x k : Bytes} {tr : ProofTrace} (h : FstPub ⟪senc(x, k), k⟫ tr) : x.Publishable tr := by
  obtain ⟨a, b, he, ha⟩ := h
  obtain ⟨rfl, -⟩ := tuple2_inj he
  exact sencPlain ha

/-- The server's certificate `cert(kempk(~skS))` (D220). -/
theorem certPub {k : Bytes} {tr : ProofTrace} (hk : KK k tr) (hs : SrvKey k tr.erase) :
    (cert(kempk(k))).Publishable tr := by
  rw [fs_cert, fs_kempk]
  refine ⟨node_Invariant_priv (by decide) cert_role cert_priv (by simpa using (kempk_pub hk.inv).1), ?_⟩
  rw [node_label_priv (by decide) cert_role cert_priv]
  intro trL hL _
  exact ⟨k, rfl, hs.later hL⟩

/-- **A publishable certificate `cert(m)` is a server's**: `m = kempk(k)` for a server key `k` (D220). -/
theorem srvPk_of_cert {m : Bytes} {trP : ProofTrace} (hinv : trP.Invariant) (h : (cert(m)).Publishable trP) :
    SrvPk m trP := by
  rw [fs_cert] at h
  have hc := h.2 trP.erase (Trace.le_refl _) (Label.isCorrupt_pub _)
  rw [node_label_priv (by decide) cert_role cert_priv] at hc
  obtain ⟨k, rfl, i, hi⟩ := hc
  have := stored_inv hinv hi
  exact ⟨k, rfl, KK.later (Trace.prefix_le trP i) this⟩

/-- A MAC of a transcript `htrans(z)`: its key is not a server's finished key, or `AcceptS()` was logged. -/
theorem hmacPub {K z : Bytes} {tr : ProofTrace} (hk : K.Invariant tr) (hz : z.Invariant tr)
    (h : ∀ ms, K = node "hkdfexp" [ms, pub "sfinished", pub "null"] → Logged Action.AcceptS tr.erase) :
    (hmac(K, htrans(z))).Publishable tr := by
  rw [fs_hmac, fs_htrans]
  have hzi : (node "htrans" [z]).Invariant tr := by
    have := genInv (f := "htrans") (args := [z]) (by decide) (by decide) (by simpa using hz)
    rwa [fs_htrans] at this
  exact mac_publishable hmac_role (by decide) hk hzi
    (.inl ⟨fun k he => absurd (node_inj he).1 (by decide), fun ms z' hK _ => h ms hK⟩)

/-- The client's finished key is not the server's. -/
theorem cfin_ne {MS ms : Bytes} : hkdfexp(MS, pub "cfinished", pub "null") ≠ node "hkdfexp" [ms, pub "sfinished", pub "null"] := by
  rw [fs_hkdfexp]; intro he
  have := (node_inj he).2
  simp only [List.cons.injEq, and_true] at this
  exact absurd (pub_eq_pub.1 this.2) (by decide)

/-- **The client's check of `SF`**: a publishable `hmac(fks, htrans(z))` with the server's finished key `fks`
    of the client's KEM secret `sss`: either its MAC predicate holds (`AcceptS()` was logged) or `fks` is
    publishable, and with it `sss`, whose label `kL` is then corrupt (`Compromise()` was logged). -/
theorem auth_of_check {dES sss z e : Bytes} {tr : ProofTrace} (hk : KK sss tr)
    (h : (hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(dES, sss), pub "derived", htrans(z)), e), pub "sfinished", pub "null"),
      htrans(z))).Publishable tr) : AuthOK tr := by
  rw [fs_hmac] at h
  have hr : "hmac" ∉ reserved := by decide
  have hi := h.1
  rw [node_Invariant, shape_role hmac_role hr] at hi
  rcases hi.2 with ⟨-, hm⟩ | hp
  · exact AuthOK.ofS (hm _ _ (fs_hkdfexp _ _ _) (fs_htrans z))
  · have h1 := genArg (f := "hkdfexp") (by decide) (by decide) hp (a := hkdfext(hkdfexp(hkdfext(dES, sss), pub "derived", htrans(z)), e)) (by simp)
    have h2 := genArg (f := "hkdfext") (by decide) (by decide) h1 (a := hkdfexp(hkdfext(dES, sss), pub "derived", htrans(z))) (by simp)
    have h3 := genArg (f := "hkdfexp") (by decide) (by decide) h2 (a := hkdfext(dES, sss)) (by simp)
    have h4 := genArg (f := "hkdfext") (by decide) (by decide) h3 (a := sss) (by simp)
    exact hk.auth h4

/-! ## The restricted transition system -/

/-- The steps keep the restriction `predicate_eq`. -/
abbrev P : ExecTrace → Prop := predicate_eq

theorem P_closed : PrefixClosed P := fun _ _ hle h i a b hi => h i a b (actionAt_later hle hi)

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

/-- The label of the server keys and of the client's KEM secret. -/
abbrev LK (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => kL, fun _ => Usage.nothing)

theorem Init_ok : RuleInvR P Init (LR _) := ⟨by kem_rule Init⟩
theorem p_0__ok : RuleInvR P p_0_ (LR _) := ⟨by kem_rule p_0_⟩
theorem p_1__ok : RuleInvR P p_1_ (LR _) := ⟨by kem_rule p_1_⟩
theorem p_0_1_ok : RuleInvR P p_0_1 (LR _) := ⟨by kem_rule p_0_1⟩
theorem Pnull_0_11_ok : RuleInvR P Pnull_0_11 (LR _) := ⟨by kem_rule Pnull_0_11⟩
theorem outTCPSYN_0_111_ok : RuleInvR P outTCPSYN_0_111 (LR _) := ⟨by kem_rule outTCPSYN_0_111⟩
theorem inTCPACK_0_1111_ok : RuleInvR P inTCPACK_0_1111 (LR _) := ⟨by kem_rule inTCPACK_0_1111⟩
theorem newskeskey_0_11111_ok : RuleInvR P newskeskey_0_11111 (LR _) := ⟨by kem_rule newskeskey_0_11111⟩
theorem newrc_0_111111_ok : RuleInvR P newrc_0_111111 (LR _) := ⟨by kem_rule newrc_0_111111⟩
theorem outCLIENTHellokempkskeskeyrc_0_1111111_ok : RuleInvR P outCLIENTHellokempkskeskeyrc_0_1111111 (LR _) := ⟨by kem_rule outCLIENTHellokempkskeskeyrc_0_1111111⟩
theorem inSERVERHellocters_0_11111111_ok : RuleInvR P inSERVERHellocters_0_11111111 (LR _) := ⟨by kem_rule inSERVERHellocters_0_11111111⟩
theorem eventTest_0_111111111_ok : RuleInvR P eventTest_0_111111111 (LR _) := ⟨by kem_rule eventTest_0_111111111⟩
theorem letssekemdeccteskeskey_0_1111111111_ok : RuleInvR P letssekemdeccteskeskey_0_1111111111 (LR _) := ⟨by kem_rule letssekemdeccteskeskey_0_1111111111⟩
theorem letssekemdeccteskeskey_1_1111111111_ok : RuleInvR P letssekemdeccteskeskey_1_1111111111 (LR _) := ⟨by kem_rule letssekemdeccteskeskey_1_1111111111⟩
theorem letssekemdeccteskeskey_2_1111111111_ok : RuleInvR P letssekemdeccteskeskey_2_1111111111 (LR _) := ⟨by kem_rule letssekemdeccteskeskey_2_1111111111⟩
theorem inservercert_0_11111111111_ok : RuleInvR P inservercert_0_11111111111 (LR _) := ⟨by kem_rule inservercert_0_11111111111⟩
theorem letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_0_111111111111_ok : RuleInvR P letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_0_111111111111 (LR _) := ⟨by kem_rule letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_0_111111111111⟩
theorem letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_1_111111111111_ok : RuleInvR P letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_1_111111111111 (LR _) := ⟨by kem_rule letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_1_111111111111⟩
theorem letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_2_111111111111_ok : RuleInvR P letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_2_111111111111 (LR _) := ⟨by kem_rule letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_2_111111111111⟩
theorem letServerCertcertpkdecservercert_0_1111111111111_ok : RuleInvR P letServerCertcertpkdecservercert_0_1111111111111 (LR _) := ⟨by kem_rule letServerCertcertpkdecservercert_0_1111111111111⟩
theorem letServerCertcertpkdecservercert_1_1111111111111_ok : RuleInvR P letServerCertcertpkdecservercert_1_1111111111111 (LR _) := ⟨by kem_rule letServerCertcertpkdecservercert_1_1111111111111⟩
theorem letpksgetcertcertpk_0_11111111111111_ok : RuleInvR P letpksgetcertcertpk_0_11111111111111 (LR _) := ⟨by kem_rule letpksgetcertcertpk_0_11111111111111⟩
theorem letpksgetcertcertpk_1_11111111111111_ok : RuleInvR P letpksgetcertcertpk_1_11111111111111 (LR _) := ⟨by kem_rule letpksgetcertcertpk_1_11111111111111⟩
theorem letpksgetcertcertpk_2_11111111111111_ok : RuleInvR P letpksgetcertcertpk_2_11111111111111 (LR _) := ⟨by kem_rule letpksgetcertcertpk_2_11111111111111⟩
theorem newsss_0_111111111111111_ok : RuleInvR P newsss_0_111111111111111 (LK _) := ⟨by kem_rule newsss_0_111111111111111⟩
theorem outsencClientKemkemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranskempkskeskeyrccters_0_1111111111111111_ok : RuleInvR P outsencClientKemkemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranskempkskeskeyrccters_0_1111111111111111 (LR _) := ⟨by kem_rule outsencClientKemkemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranskempkskeskeyrccters_0_1111111111111111⟩
theorem outsencClientFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranskempkskeskeyrccterspkskemencssspks_0_11111111111111111_ok : RuleInvR P outsencClientFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranskempkskeskeyrccterspkskemencssspks_0_11111111111111111 (LR _) := ⟨by kem_rule outsencClientFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranskempkskeskeyrccterspkskemencssspks_0_11111111111111111⟩
theorem inserverfin_0_111111111111111111_ok : RuleInvR P inserverfin_0_111111111111111111 (LR _) := ⟨by kem_rule inserverfin_0_111111111111111111⟩
theorem letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111_ok : RuleInvR P letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111 (LR _) := ⟨by kem_rule letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111⟩
theorem letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_1_1111111111111111111_ok : RuleInvR P letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_1_1111111111111111111 (LR _) := ⟨by kem_rule letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_1_1111111111111111111⟩
theorem letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_2_1111111111111111111_ok : RuleInvR P letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_2_1111111111111111111 (LR _) := ⟨by kem_rule letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_2_1111111111111111111⟩
theorem letServerFinishedSFdecserverfin_0_11111111111111111111_ok : RuleInvR P letServerFinishedSFdecserverfin_0_11111111111111111111 (LR _) := ⟨by kem_rule letServerFinishedSFdecserverfin_0_11111111111111111111⟩
theorem letServerFinishedSFdecserverfin_1_11111111111111111111_ok : RuleInvR P letServerFinishedSFdecserverfin_1_11111111111111111111 (LR _) := ⟨by kem_rule letServerFinishedSFdecserverfin_1_11111111111111111111⟩
/-- **The client's check of `SF`** (`predicate_eq`): `SF = hmac(fks, CHCKC)` is publishable, so the
    client's state records `AuthOK` (`auth_of_check`). -/
theorem ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111_ok : RuleInvR P ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111 (LR _) := ⟨by
  kem_pre ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111
  refine ⟨by simp [Tamarin.eventInv_mkInstance, ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111, Tamarin.ActInv.inv],
    fun tr' hle hinv' hlog hP => ⟨?_, by simp [ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111]⟩⟩
  have he := hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111]; exact ⟨rfl, rfl⟩))
  have hauth : AuthOK tr := auth_of_check ‹KK σ.«sss.1» tr› (he ▸ ‹σ.«SF.1».Publishable tr›)
  rule_concs ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111
  split_conj
  all_goals first
    | exact AuthOK.later hle hauth
    | kem_conc ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111⟩
theorem ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_1_111111111111111111111_ok : RuleInvR P ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_1_111111111111111111111 (LR _) := ⟨by kem_rule ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_1_111111111111111111111⟩
theorem eventClientKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscaptrhtranskempkskeskeyrccterspkskemencssspkshmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111111_ok : RuleInvR P eventClientKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscaptrhtranskempkskeskeyrccterspkskemencssspkshmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111111 (LR _) := ⟨by kem_rule eventClientKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscaptrhtranskempkskeskeyrccterspkskemencssspkshmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111111⟩
theorem eventAcceptP_0_11111111111111111111111_ok : RuleInvR P eventAcceptP_0_11111111111111111111111 (LR _) := ⟨by kem_rule eventAcceptP_0_11111111111111111111111⟩
theorem p_0_111111111111111111111111_ok : RuleInvR P p_0_111111111111111111111111 (LR _) := ⟨by kem_rule p_0_111111111111111111111111⟩
theorem p_0_1111111111111111111112_ok : RuleInvR P p_0_1111111111111111111112 (LR _) := ⟨by kem_rule p_0_1111111111111111111112⟩
theorem p_0_12_ok : RuleInvR P p_0_12 (LR _) := ⟨by kem_rule p_0_12⟩
theorem p_1_12_ok : RuleInvR P p_1_12 (LR _) := ⟨by kem_rule p_1_12⟩
theorem newskSskey_0_121_ok : RuleInvR P newskSskey_0_121 (LK _) := ⟨by kem_rule newskSskey_0_121⟩
/-- `!Semistate_12111(~skS)`: the consumed `State_1211(~skS)` is stored, so `~skS` is a server key. -/
theorem p_0_1211_ok : RuleInvR P p_0_1211 (LR _) := ⟨by
  kem_pre p_0_1211
  have hsk : SrvKey σ.«skS.1» tr.erase := by
    match hs, hlen with
    | [h0], _ => exact ⟨h0, hst (Prem.linear (LFact.user (Fact.State_1211 σ.«skS.1»)), h0) (by simp [p_0_1211])⟩
  kem_post p_0_1211⟩
theorem p_1_1211_ok : RuleInvR P p_1_1211 (LR _) := ⟨by kem_rule p_1_1211⟩
theorem p_0_12111_ok : RuleInvR P p_0_12111 (LR _) := ⟨by kem_rule p_0_12111⟩
theorem SskSskey_0_121111_ok : RuleInvR P SskSskey_0_121111 (LR _) := ⟨by kem_rule SskSskey_0_121111⟩
theorem p_0_1211111_ok : RuleInvR P p_0_1211111 (LR _) := ⟨by kem_rule p_0_1211111⟩
theorem p_1_1211111_ok : RuleInvR P p_1_1211111 (LR _) := ⟨by kem_rule p_1_1211111⟩
theorem inTCPSYN_0_12111111_ok : RuleInvR P inTCPSYN_0_12111111 (LR _) := ⟨by kem_rule inTCPSYN_0_12111111⟩
theorem outTCPACK_0_121111111_ok : RuleInvR P outTCPACK_0_121111111 (LR _) := ⟨by kem_rule outTCPACK_0_121111111⟩
theorem inCLIENTHellopkerc_0_1211111111_ok : RuleInvR P inCLIENTHellopkerc_0_1211111111 (LR _) := ⟨by kem_rule inCLIENTHellopkerc_0_1211111111⟩
theorem newsse_0_12111111111_ok : RuleInvR P newsse_0_12111111111 (LR _) := ⟨by kem_rule newsse_0_12111111111⟩
theorem newrs_0_121111111111_ok : RuleInvR P newrs_0_121111111111 (LR _) := ⟨by kem_rule newrs_0_121111111111⟩
theorem outSERVERHellokemencssepkers_0_1211111111111_ok : RuleInvR P outSERVERHellokemencssepkers_0_1211111111111 (LR _) := ⟨by kem_rule outSERVERHellokemencssepkers_0_1211111111111⟩
theorem outsencServerCertcertkempkskSskeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranspkerckemencssepkers_0_12111111111111_ok : RuleInvR P outsencServerCertcertkempkskSskeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranspkerckemencssepkers_0_12111111111111 (LR _) := ⟨by kem_rule outsencServerCertcertkempkskSskeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranspkerckemencssepkers_0_12111111111111⟩
theorem inclientkem_0_121111111111111_ok : RuleInvR P inclientkem_0_121111111111111 (LR _) := ⟨by kem_rule inclientkem_0_121111111111111⟩
theorem letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_0_1211111111111111_ok : RuleInvR P letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_0_1211111111111111 (LR _) := ⟨by kem_rule letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_0_1211111111111111⟩
theorem letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_1_1211111111111111_ok : RuleInvR P letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_1_1211111111111111 (LR _) := ⟨by kem_rule letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_1_1211111111111111⟩
theorem letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_2_1211111111111111_ok : RuleInvR P letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_2_1211111111111111 (LR _) := ⟨by kem_rule letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_2_1211111111111111⟩
theorem letClientKemctsdecclientkem_0_12111111111111111_ok : RuleInvR P letClientKemctsdecclientkem_0_12111111111111111 (LR _) := ⟨by kem_rule letClientKemctsdecclientkem_0_12111111111111111⟩
theorem letClientKemctsdecclientkem_1_12111111111111111_ok : RuleInvR P letClientKemctsdecclientkem_1_12111111111111111 (LR _) := ⟨by kem_rule letClientKemctsdecclientkem_1_12111111111111111⟩
theorem letssskemdecctsskSskey_0_121111111111111111_ok : RuleInvR P letssskemdecctsskSskey_0_121111111111111111 (LR _) := ⟨by kem_rule letssskemdecctsskSskey_0_121111111111111111⟩
theorem letssskemdecctsskSskey_1_121111111111111111_ok : RuleInvR P letssskemdecctsskSskey_1_121111111111111111 (LR _) := ⟨by kem_rule letssskemdecctsskSskey_1_121111111111111111⟩
theorem letssskemdecctsskSskey_2_121111111111111111_ok : RuleInvR P letssskemdecctsskSskey_2_121111111111111111 (LR _) := ⟨by kem_rule letssskemdecctsskSskey_2_121111111111111111⟩
theorem eventServerKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111_ok : RuleInvR P eventServerKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111 (LR _) := ⟨by kem_rule eventServerKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111⟩
theorem inclientfin_0_12111111111111111111_ok : RuleInvR P inclientfin_0_12111111111111111111 (LR _) := ⟨by kem_rule inclientfin_0_12111111111111111111⟩
theorem letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_0_121111111111111111111_ok : RuleInvR P letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_0_121111111111111111111 (LR _) := ⟨by kem_rule letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_0_121111111111111111111⟩
theorem letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_1_121111111111111111111_ok : RuleInvR P letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_1_121111111111111111111 (LR _) := ⟨by kem_rule letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_1_121111111111111111111⟩
theorem letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_2_121111111111111111111_ok : RuleInvR P letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_2_121111111111111111111 (LR _) := ⟨by kem_rule letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_2_121111111111111111111⟩
theorem letClientFinishedCFdecclientfin_0_1211111111111111111111_ok : RuleInvR P letClientFinishedCFdecclientfin_0_1211111111111111111111 (LR _) := ⟨by kem_rule letClientFinishedCFdecclientfin_0_1211111111111111111111⟩
theorem letClientFinishedCFdecclientfin_1_1211111111111111111111_ok : RuleInvR P letClientFinishedCFdecclientfin_1_1211111111111111111111 (LR _) := ⟨by kem_rule letClientFinishedCFdecclientfin_1_1211111111111111111111⟩
theorem ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_0_12111111111111111111111_ok : RuleInvR P ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_0_12111111111111111111111 (LR _) := ⟨by kem_rule ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_0_12111111111111111111111⟩
theorem ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_1_12111111111111111111111_ok : RuleInvR P ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_1_12111111111111111111111 (LR _) := ⟨by kem_rule ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_1_12111111111111111111111⟩
theorem eventAcceptS_0_121111111111111111111111_ok : RuleInvR P eventAcceptS_0_121111111111111111111111 (LR _) := ⟨by kem_rule eventAcceptS_0_121111111111111111111111⟩
theorem outsencServerFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptysfinishednullhtranspkerckemencssepkerskempkskSskeyctshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111111111_ok : RuleInvR P outsencServerFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptysfinishednullhtranspkerckemencssepkerskempkskSskeyctshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111111111 (LR _) := ⟨by kem_rule outsencServerFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptysfinishednullhtranspkerckemencssepkerskempkskSskeyctshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111111111⟩
theorem p_0_12111111111111111111111111_ok : RuleInvR P p_0_12111111111111111111111111 (LR _) := ⟨by kem_rule p_0_12111111111111111111111111⟩
theorem p_0_121111111111111111111112_ok : RuleInvR P p_0_121111111111111111111112 (LR _) := ⟨by kem_rule p_0_121111111111111111111112⟩
theorem incompromise_0_121112_ok : RuleInvR P incompromise_0_121112 (LR _) := ⟨by kem_rule incompromise_0_121112⟩
theorem eventCompromise_0_1211121_ok : RuleInvR P eventCompromise_0_1211121 (LR _) := ⟨by kem_rule eventCompromise_0_1211121⟩
theorem outskSskey_0_12111211_ok : RuleInvR P outskSskey_0_12111211 (LR _) := ⟨by kem_rule outskSskey_0_12111211⟩
theorem p_0_121112111_ok : RuleInvR P p_0_121112111 (LR _) := ⟨by kem_rule p_0_121112111⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Init_ok⟩
  · exact ⟨_, p_0__ok⟩
  · exact ⟨_, p_1__ok⟩
  · exact ⟨_, p_0_1_ok⟩
  · exact ⟨_, Pnull_0_11_ok⟩
  · exact ⟨_, outTCPSYN_0_111_ok⟩
  · exact ⟨_, inTCPACK_0_1111_ok⟩
  · exact ⟨_, newskeskey_0_11111_ok⟩
  · exact ⟨_, newrc_0_111111_ok⟩
  · exact ⟨_, outCLIENTHellokempkskeskeyrc_0_1111111_ok⟩
  · exact ⟨_, inSERVERHellocters_0_11111111_ok⟩
  · exact ⟨_, eventTest_0_111111111_ok⟩
  · exact ⟨_, letssekemdeccteskeskey_0_1111111111_ok⟩
  · exact ⟨_, letssekemdeccteskeskey_1_1111111111_ok⟩
  · exact ⟨_, letssekemdeccteskeskey_2_1111111111_ok⟩
  · exact ⟨_, inservercert_0_11111111111_ok⟩
  · exact ⟨_, letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_0_111111111111_ok⟩
  · exact ⟨_, letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_1_111111111111_ok⟩
  · exact ⟨_, letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_2_111111111111_ok⟩
  · exact ⟨_, letServerCertcertpkdecservercert_0_1111111111111_ok⟩
  · exact ⟨_, letServerCertcertpkdecservercert_1_1111111111111_ok⟩
  · exact ⟨_, letpksgetcertcertpk_0_11111111111111_ok⟩
  · exact ⟨_, letpksgetcertcertpk_1_11111111111111_ok⟩
  · exact ⟨_, letpksgetcertcertpk_2_11111111111111_ok⟩
  · exact ⟨_, newsss_0_111111111111111_ok⟩
  · exact ⟨_, outsencClientKemkemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranskempkskeskeyrccters_0_1111111111111111_ok⟩
  · exact ⟨_, outsencClientFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranskempkskeskeyrccterspkskemencssspks_0_11111111111111111_ok⟩
  · exact ⟨_, inserverfin_0_111111111111111111_ok⟩
  · exact ⟨_, letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111_ok⟩
  · exact ⟨_, letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_1_1111111111111111111_ok⟩
  · exact ⟨_, letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_2_1111111111111111111_ok⟩
  · exact ⟨_, letServerFinishedSFdecserverfin_0_11111111111111111111_ok⟩
  · exact ⟨_, letServerFinishedSFdecserverfin_1_11111111111111111111_ok⟩
  · exact ⟨_, ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111_ok⟩
  · exact ⟨_, ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_1_111111111111111111111_ok⟩
  · exact ⟨_, eventClientKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscaptrhtranskempkskeskeyrccterspkskemencssspkshmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111111_ok⟩
  · exact ⟨_, eventAcceptP_0_11111111111111111111111_ok⟩
  · exact ⟨_, p_0_111111111111111111111111_ok⟩
  · exact ⟨_, p_0_1111111111111111111112_ok⟩
  · exact ⟨_, p_0_12_ok⟩
  · exact ⟨_, p_1_12_ok⟩
  · exact ⟨_, newskSskey_0_121_ok⟩
  · exact ⟨_, p_0_1211_ok⟩
  · exact ⟨_, p_1_1211_ok⟩
  · exact ⟨_, p_0_12111_ok⟩
  · exact ⟨_, SskSskey_0_121111_ok⟩
  · exact ⟨_, p_0_1211111_ok⟩
  · exact ⟨_, p_1_1211111_ok⟩
  · exact ⟨_, inTCPSYN_0_12111111_ok⟩
  · exact ⟨_, outTCPACK_0_121111111_ok⟩
  · exact ⟨_, inCLIENTHellopkerc_0_1211111111_ok⟩
  · exact ⟨_, newsse_0_12111111111_ok⟩
  · exact ⟨_, newrs_0_121111111111_ok⟩
  · exact ⟨_, outSERVERHellokemencssepkers_0_1211111111111_ok⟩
  · exact ⟨_, outsencServerCertcertkempkskSskeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranspkerckemencssepkers_0_12111111111111_ok⟩
  · exact ⟨_, inclientkem_0_121111111111111_ok⟩
  · exact ⟨_, letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_0_1211111111111111_ok⟩
  · exact ⟨_, letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_1_1211111111111111_ok⟩
  · exact ⟨_, letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_2_1211111111111111_ok⟩
  · exact ⟨_, letClientKemctsdecclientkem_0_12111111111111111_ok⟩
  · exact ⟨_, letClientKemctsdecclientkem_1_12111111111111111_ok⟩
  · exact ⟨_, letssskemdecctsskSskey_0_121111111111111111_ok⟩
  · exact ⟨_, letssskemdecctsskSskey_1_121111111111111111_ok⟩
  · exact ⟨_, letssskemdecctsskSskey_2_121111111111111111_ok⟩
  · exact ⟨_, eventServerKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111_ok⟩
  · exact ⟨_, inclientfin_0_12111111111111111111_ok⟩
  · exact ⟨_, letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_0_121111111111111111111_ok⟩
  · exact ⟨_, letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_1_121111111111111111111_ok⟩
  · exact ⟨_, letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_2_121111111111111111111_ok⟩
  · exact ⟨_, letClientFinishedCFdecclientfin_0_1211111111111111111111_ok⟩
  · exact ⟨_, letClientFinishedCFdecclientfin_1_1211111111111111111111_ok⟩
  · exact ⟨_, ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_0_12111111111111111111111_ok⟩
  · exact ⟨_, ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_1_12111111111111111111111_ok⟩
  · exact ⟨_, eventAcceptS_0_121111111111111111111111_ok⟩
  · exact ⟨_, outsencServerFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptysfinishednullhtranspkerckemencssepkerskempkskSskeyctshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111111111_ok⟩
  · exact ⟨_, p_0_12111111111111111111111111_ok⟩
  · exact ⟨_, p_0_121111111111111111111112_ok⟩
  · exact ⟨_, incompromise_0_121112_ok⟩
  · exact ⟨_, eventCompromise_0_1211121_ok⟩
  · exact ⟨_, outskSskey_0_12111211_ok⟩
  · exact ⟨_, p_0_121112111_ok⟩

/-! ## The lemma -/

/-- **`auth`**: the client logs `AcceptP()` after its check of `SF`, whose state records that `AcceptS()` was
    logged before or `Compromise()` was logged. -/
theorem auth_proof : auth := by
  rintro tr h _ ⟨hpeq, -⟩ i hA
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hpeq
  obtain ⟨_, _, _, hauth⟩ := act_inv hinv hA
  rcases (hauth : AuthOK _) with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hji, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hji⟩
  · rw [Trace.erase_prefix] at hj
    exact .inr ⟨j, (actionAt_prefix hj).2⟩

end KEMTLS
