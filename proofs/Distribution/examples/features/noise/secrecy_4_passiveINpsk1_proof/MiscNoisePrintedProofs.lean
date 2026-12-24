/- Adapted from `Distribution/examples/features/noise/secrecy_4_passiveINpsk1/NoiseINpsk1Proofs.lean`: the same proofs, of the lemmas of
   `examples/features/noise/secrecy_4_passiveINpsk1_proof.spthy` (Tamarin's printed proof of the
   theory), whose module `MiscNoisePrinted` has the original's rules. -/
/-
  The eight lemmas of
  `examples/features/noise/secrecy_4_passiveINpsk1.spthy` whose conditions include `RevealPsk(psk)`
  (`Secrecy_INpsk1_4_for_{Responder,Initiator}_unless_active_or_…reveal_psk_AnyTime_end`), proven
  with DyLean's methodology, without hypotheses. The translation renamed the theory's `verify` to
  `verify_u`; its `aead/4` has the label library's role `aead`.

  The labels: a pre-shared key is corrupt once `RevealPsk` of it is logged, static and ephemeral
  keys once `RevealLtk`, `RevealEk` of their public values are; hashes are public (`hashLabel`), and
  `kdf1`, `kdf2`, `kdf3` have their argument's label, so a tuple's key derivation is corrupt only if
  each component is. A session identifier `~id` (initiator or responder) has the label of its
  pre-shared key (it is never sent), which links the facts of a session. From the first message on,
  the responder's chaining key includes the pre-shared key (`kdf2(<ck2, psk>)`), so it, its
  successors and its transport key `kdf2(ck)` are corrupt only if the session's identifier is. The
  responder's secret has the pre-shared key's label; `R_Snd_to_I` encrypts it under the transport
  key, an honest `aead`.

  The initiator receives the secret. The channel's messages record (`chanOk`) that a transport
  message `<n, aead(k, n, '0', msg)>` is under an initiator's `kdf1(ck)` or under a responder's
  `kdf2(ck)` whose final chaining key `ck` has the shape `kdf1(<kdf1(<kdf1(<kdf2(<x, p>), a>), b>), c>)`
  (`ck2`) with `msg` of `p`'s label. The initiator decrypts with its own `kdf2(ck_I)`; equal keys give
  equal chaining keys, so the same `p` (`ck2_inj`): the secret has the initiator's pre-shared key's
  label.
-/
import Distribution.examples.features.noise.secrecy_4_passiveINpsk1_proof.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

/- Proof search treats `app`, the normalising constructor, as opaque: comparing two message terms never runs the normaliser, so `assumption` and `apply` fail
    or succeed at once where they used to unfold `app` and the Diffie-Hellman normaliser (the
    file's own hypothesis matcher is gone). The kernel, which checks the proofs, is unaffected. -/
attribute [local irreducible] Tamarin.app

namespace secrecy_4_passive_INpsk1

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- `'g'^x`. -/
abbrev gx (x : Bytes) : Bytes := pub "g" ^ₜ x

def pskL (k : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.RevealPsk k))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

def ltkL (P : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.RevealLtk P))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

def ekL (E : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.RevealEk E))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The values satisfy their invariants. -/
def allInv (xs : List Bytes) (tr : ProofTrace) : Prop := ∀ x ∈ xs, x.Invariant tr

theorem allInv_later {xs : List Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : allInv xs tr1) : allInv xs tr2 :=
  fun x hx => Bytes.Invariant.mono_fast _ _ _ hle (h x hx)

/-- A value with a fixed label. -/
def labOk (x : Bytes) (L : Label) (tr : ProofTrace) : Prop := isFresh x = true ∧ x.Invariant tr ∧ x.label tr = L

theorem labOk_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : labOk x L tr1) :
    labOk x L tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

/-- A responder's session identifier has the label of its pre-shared key. -/
def idOk (id psk : Bytes) (tr : ProofTrace) : Prop := id.Invariant tr ∧ id.label tr = pskL psk

theorem idOk_later {id psk : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : idOk id psk tr1) : idOk id psk tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

/-- `x` is corrupt only if the session identifier `id` is. -/
def below (x id : Bytes) (tr : ProofTrace) : Prop :=
  x.Invariant tr ∧ id.Invariant tr ∧ ∀ trL, (x.label tr).IsCorrupt trL → (id.label tr).IsCorrupt trL

theorem below_later {x id : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : below x id tr1) : below x id tr2 := by
  obtain ⟨hx, hi, hc⟩ := h
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hx, Bytes.Invariant.mono_fast _ _ _ hle hi, ?_⟩
  rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hx),
    ← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]
  exact hc

/-- `ck = kdf2(<x, psk>)`: a chaining key after the pre-shared key. -/
def ck1 (ck psk : Bytes) : Prop := ∃ x, ck = kdf2(⟪x, psk⟫)

/-- `ck = kdf1(<kdf1(<kdf1(<c1, a>), b>), c>)` with `ck1 c1 psk`: the final chaining key. -/
def ck2 (ck psk : Bytes) : Prop :=
  ∃ c1 a b c, ck1 c1 psk ∧ ck = kdf1(⟪kdf1(⟪kdf1(⟪c1, a⟫), b⟫), c⟫)

/-- A transport message `<n, aead(k, n, '0', msg)>` on the channel: under an initiator's key
    `kdf1(ck)`, or under a responder's key `kdf2(ck)` with a secret of the pre-shared key's label. -/
def chanOk (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ n k msg, m = ⟪n, aead(k, n, pub "0", msg)⟫ →
    (∃ ck, k = kdf1(ck)) ∨ (∃ ck p, k = kdf2(ck) ∧ ck2 ck p ∧ msg.Invariant tr ∧ msg.label tr = pskL p)

theorem chanOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanOk m tr1) : chanOk m tr2 := by
  intro n k msg hm
  rcases h n k msg hm with h | ⟨ck, p, hk, hc, hi, hl⟩
  · exact .inl h
  · exact .inr ⟨ck, p, hk, hc, Bytes.Invariant.mono_fast _ _ _ hle hi,
      by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl⟩

/-- A channel message. -/
def msgOk (m : Bytes) (tr : ProofTrace) : Prop := m.Publishable tr ∧ chanOk m tr

theorem msgOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : msgOk m tr1) : msgOk m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, chanOk_later hle h.2⟩

/-- A session's transport key `kdf2(ck)` (and `kdf1(ck)`) after its pre-shared key. -/
def trOk (id k1 k2 : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ck p, k1 = kdf1(ck) ∧ k2 = kdf2(ck) ∧ ck2 ck p ∧ idOk id p tr

theorem trOk_later {id k1 k2 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : trOk id k1 k2 tr1) :
    trOk id k1 k2 tr2 := by
  obtain ⟨ck, p, h1, h2, h3, h4⟩ := h
  exact ⟨ck, p, h1, h2, h3, idOk_later hle h4⟩

/-- A received transport secret has the label of the session's pre-shared key. -/
def recvOk (id m : Bytes) (tr : ProofTrace) : Prop := m.Invariant tr ∧ ∃ p, idOk id p tr ∧ m.label tr = pskL p

theorem recvOk_later {id m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : recvOk id m tr1) : recvOk id m tr2 := by
  obtain ⟨hi, p, hid, hl⟩ := h
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hi, p, idOk_later hle hid,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Init_Handshake_Initiator id pro s psk => idOk id psk tr ∧ allInv [pro, s, psk] tr ∧ isFresh s = true
    | .HandshakeState_Initiator_0 id hash ck s psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck, s, psk] tr ∧ isFresh s = true
    | .HandshakeState_Initiator_1 id hash ck k e s psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck, k, e, s, psk] tr ∧ isFresh s = true ∧ ck1 ck psk
    | .HandshakeState_Initiator_2 id hash ck k e re s psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck, k, e, re, s, psk] tr ∧ ck2 ck psk
    | .Transport_Initiator id k1 k2 => allInv [k1, k2] tr ∧ trOk id k1 k2 tr
    | .SessionId _ h => h.Publishable tr
    | .Handshake_Snd_1 _ p => p.Publishable tr
    | .Handshake_Snd_2 _ p => p.Publishable tr
    | .I_Snd _ n m => n.Publishable tr ∧ m.Publishable tr
    | .R_Snd id n m => n.Publishable tr ∧ m.Invariant tr ∧ ∃ psk, idOk id psk tr ∧ m.label tr = pskL psk
    | .I_Recv id _ m => recvOk id m tr
    | .Send m => msgOk m tr
    | .Receivable m => msgOk m tr
    | .Recv m => msgOk m tr
    | .Ek e => labOk e (ekL (gx e)) tr
    | .RevealableEk e => labOk e (ekL (gx e)) tr
    | .Pk k p => labOk k (ltkL (gx k)) tr ∧ p = gx k
    | .Psk k => labOk k (pskL k) tr
    | .Init_Handshake_Responder id pro psk => idOk id psk tr ∧ allInv [pro] tr ∧ labOk psk (pskL psk) tr
    | .HandshakeState_Responder_0 id hash ck psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck] tr ∧ labOk psk (pskL psk) tr
    | .HandshakeState_Responder_1 id hash ck k re rs psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [k, re, rs, psk] tr ∧ below ck id tr ∧ ck1 ck psk
    | .HandshakeState_Responder_2 id hash ck k e re rs psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [k, e, re, rs, psk] tr ∧ below ck id tr ∧ ck2 ck psk
    | .Transport_Responder id k1 k2 => allInv [k1] tr ∧ below k2 id tr ∧ trOk id k1 k2 tr
    | .St_Initiator_0 id _ psk => idOk id psk tr
    | .St_Initiator_1 id _ psk => idOk id psk tr
    | .St_Initiator_2 id _ _ psk => idOk id psk tr
    | .St_Initiator_3 id _ _ _ psk => idOk id psk tr
    | .St_Responder_0 id psk => idOk id psk tr
    | .St_Responder_1 id psk => idOk id psk tr
    | .St_Responder_2 id _ _ psk => idOk id psk tr
    | .St_Responder_3 id _ _ _ psk => idOk id psk tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Init_Handshake_Initiator id pro s psk => exact ⟨idOk_later hle h.1, allInv_later hle h.2.1, h.2.2⟩
    | HandshakeState_Initiator_0 id hash ck s psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1, h.2.2.2⟩
    | HandshakeState_Initiator_1 id hash ck k e s psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1, h.2.2.2⟩
    | HandshakeState_Initiator_2 id hash ck k e re s psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1, h.2.2.2⟩
    | Transport_Initiator id k1 k2 => exact ⟨allInv_later hle h.1, trOk_later hle h.2⟩
    | SessionId _ h' => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Handshake_Snd_1 _ p => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Handshake_Snd_2 _ p => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | I_Snd _ n m => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | R_Snd id n m =>
      obtain ⟨hn, hm, psk, hid, hl⟩ := h
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hn, Bytes.Invariant.mono_fast _ _ _ hle hm, psk,
        idOk_later hle hid, by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hm)]; exact hl⟩
    | I_Recv id _ m => exact recvOk_later hle h
    | Send m => exact msgOk_later hle h
    | Receivable m => exact msgOk_later hle h
    | Recv m => exact msgOk_later hle h
    | Ek e => exact labOk_later hle h
    | RevealableEk e => exact labOk_later hle h
    | Pk k p => exact ⟨labOk_later hle h.1, h.2⟩
    | Psk k => exact labOk_later hle h
    | Init_Handshake_Responder id pro psk => exact ⟨idOk_later hle h.1, allInv_later hle h.2.1, labOk_later hle h.2.2⟩
    | HandshakeState_Responder_0 id hash ck psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1,
        labOk_later hle h.2.2.2⟩
    | HandshakeState_Responder_1 id hash ck k re rs psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1,
        below_later hle h.2.2.2.1, h.2.2.2.2⟩
    | HandshakeState_Responder_2 id hash ck k e re rs psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1,
        below_later hle h.2.2.2.1, h.2.2.2.2⟩
    | Transport_Responder id k1 k2 => exact ⟨allInv_later hle h.1, below_later hle h.2.1, trOk_later hle h.2.2⟩
    | St_Initiator_0 id _ psk => exact idOk_later hle h
    | St_Initiator_1 id _ psk => exact idOk_later hle h
    | St_Initiator_2 id _ _ psk => exact idOk_later hle h
    | St_Initiator_3 id _ _ _ psk => exact idOk_later hle h
    | St_Responder_0 id psk => exact idOk_later hle h
    | St_Responder_1 id psk => exact idOk_later hle h
    | St_Responder_2 id _ _ psk => exact idOk_later hle h
    | St_Responder_3 id _ _ _ psk => exact idOk_later hle h
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret_INpsk1_4_Responder _ _ _ psk msg => msg.Invariant tr ∧ msg.label tr = pskL psk
    | .Secret_INpsk1_4_Initiator _ _ _ psk msg => msg.Invariant tr ∧ msg.label tr = pskL psk
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples
#tamarin_proof_kit

/-! ## Terms -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem haead (xs : List Bytes) : app sig "aead" xs = node "aead" xs := app_free sig_known rfl (by decide)
theorem hk1 (xs : List Bytes) : app sig "kdf1" xs = node "kdf1" xs := app_free sig_known rfl (by decide)
theorem hk2 (xs : List Bytes) : app sig "kdf2" xs = node "kdf2" xs := app_free sig_known rfl (by decide)
theorem hk3 (xs : List Bytes) : app sig "kdf3" xs = node "kdf3" xs := app_free sig_known rfl (by decide)

theorem view_fresh {x : Bytes} (h : isFresh x = true) : x.view? AppF = none := by
  cases hv : x.view? AppF with
  | none => rfl
  | some v =>
    exfalso
    rw [eq_node_of_view' hv] at h
    simp [isFresh, bytes_disjoint.rnd_node] at h

theorem gx_eq {x : Bytes} (hx : isFresh x = true) : gx x = node "exp" [pub "g", x] := by
  rw [gx, ex]; exact mkExp_atom (bytes_disjoint.app_lit _) (ne_one_of_view (view_fresh hx))

theorem gx_pub {x : Bytes} {tr : ProofTrace} (hx : isFresh x = true) (hi : x.Invariant tr) : (gx x).Publishable tr := by
  rw [gx_eq hx]
  exact exp_atom_publishable (pub_publishable "g" tr) hi (dhFactors_of_none (view_fresh hx))

theorem pubInv (s : String) (tr : ProofTrace) : (pub s).Invariant tr := (pub_publishable s tr).1
theorem eInv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by rw [ex]; exact mkExp_Invariant ha hb
theorem t2 {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    ⟪a, b⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by simp [ha, hb])
theorem t3 {a b c : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) (hc : c.Invariant tr) :
    ⟪a, b, c⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by simp [ha, hb, hc])
theorem hInv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : h(x).Invariant tr := by
  rw [eh]; exact (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩
theorem k1Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : kdf1(x).Invariant tr := by
  rw [hk1]; exact node_Invariant_other rfl (by simp [hx])
theorem k2Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : kdf2(x).Invariant tr := by
  rw [hk2]; exact node_Invariant_other rfl (by simp [hx])
theorem k3Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : kdf3(x).Invariant tr := by
  rw [hk3]; exact node_Invariant_other rfl (by simp [hx])

/-- Hashes are public. -/
theorem hPub {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : h(x).Publishable tr := by
  refine ⟨hInv hx, ?_⟩
  rw [eh, node_label]
  unfold labelRule
  rw [if_neg (by decide)]
  intro trL _ hc
  simp only []
  exact .inr hc

theorem aead_role : AppRoles.role "aead" = some .aead := rfl

theorem aead_shape (k n a m : Bytes) : shape "aead" [k, n, a, m] = .aead k m [n, a] := by
  rw [shape_role aead_role (by decide)]; rfl

/-- An honest ciphertext, or one of a publishable plaintext and key, is publishable. -/
theorem aead_pub {k n a m : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hn : n.Invariant tr) (ha : a.Invariant tr)
    (hm : m.Invariant tr) (h : ((m.label tr).CanFlow (k.label tr) tr.erase ∧ AppPreds.aeadPred k [n, a] m tr) ∨
      (m.Publishable tr ∧ k.Publishable tr)) : aead(k, n, a, m).Publishable tr := by
  rw [haead]
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hn, ha, hm], by rw [aead_shape]; exact h⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide), aead_shape]
  exact Label.canFlow_refl _ _

/-- A ciphertext of a publishable plaintext is publishable. -/
theorem aead_pubm {k n a m : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hn : n.Invariant tr) (ha : a.Invariant tr)
    (hm : m.Publishable tr) : aead(k, n, a, m).Publishable tr :=
  aead_pub hk hn ha hm.1 (.inl ⟨publishable_canFlow hm _, trivial⟩)

theorem aInv {k n a m : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hn : n.Invariant tr) (ha : a.Invariant tr)
    (hm : m.Publishable tr) : aead(k, n, a, m).Invariant tr := (aead_pubm hk hn ha hm).1

/-- The invariant of a value built from hashes, key derivations, ciphertexts of public plaintexts,
    powers and tuples of values that satisfy theirs. -/
macro "inv_tac" : tactic =>
  `(tactic| repeat' (first
    | assumption
    | exact pubInv _ _
    | apply t2
    | apply t3
    | apply hInv
    | apply k1Inv
    | apply k2Inv
    | apply k3Inv
    | apply eInv
    | apply aInv))

theorem node1_corrupt {f : String} {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (hd : ¬ (f ∈ destructors ∨ f = "pk")) (hs : shape f [x] = .other)
    (h : ((node f [x]).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL := by
  rw [node_label] at h
  unfold labelRule at h
  rw [if_neg hd, hs] at h
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at h
  exact h.1

/-- A key derived from a pair is corrupt only if both components are. -/
theorem k1_corrupt {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (kdf1(⟪a, b⟫).label tr).IsCorrupt trL) :
    (a.label tr).IsCorrupt trL ∧ (b.label tr).IsCorrupt trL := by
  rw [hk1] at h
  have := tuple_corrupt sig_known rfl (node1_corrupt (by decide) rfl h)
  exact ⟨this a (by simp), this b (by simp)⟩
theorem k2_corrupt {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (kdf2(⟪a, b⟫).label tr).IsCorrupt trL) :
    (a.label tr).IsCorrupt trL ∧ (b.label tr).IsCorrupt trL := by
  rw [hk2] at h
  have := tuple_corrupt sig_known rfl (node1_corrupt (by decide) rfl h)
  exact ⟨this a (by simp), this b (by simp)⟩
theorem k1_corrupt' {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (kdf1(x).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL := by
  rw [hk1] at h; exact node1_corrupt (by decide) rfl h
theorem k2_corrupt' {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (kdf2(x).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL := by
  rw [hk2] at h; exact node1_corrupt (by decide) rfl h

/-- A value of a known label is publishable once its label is corrupt. -/
theorem lab_pub {x : Bytes} {L : Label} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = L)
    (hc : L.IsCorrupt tr.erase) : x.Publishable tr :=
  ⟨hi, by rw [hl]; intro trL hL _; exact L.isCorrupt_mono _ _ hL hc⟩

theorem k1_inj {a b a' b' : Bytes} (h : kdf1(⟪a, b⟫) = kdf1(⟪a', b'⟫)) :
    a = a' ∧ b = b' := by
  rw [hk1, hk1] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact this
theorem k2_inj {a b a' b' : Bytes} (h : kdf2(⟪a, b⟫) = kdf2(⟪a', b'⟫)) :
    a = a' ∧ b = b' := by
  rw [hk2, hk2] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact this

/-- A final chaining key determines its pre-shared key. -/
theorem ck2_inj {ck p p' : Bytes} (h : ck2 ck p) (h' : ck2 ck p') : p = p' := by
  obtain ⟨c1, a, b, c, ⟨x, rfl⟩, rfl⟩ := h
  obtain ⟨c1', a', b', c', ⟨x', rfl⟩, he⟩ := h'
  have e1 := (k1_inj he).1
  have e2 := (k1_inj e1).1
  have e3 := (k1_inj e2).1
  exact (k2_inj e3).2

theorem kdf1_ne_kdf2 {x y : Bytes} (h : kdf1(x) = kdf2(y)) : False := by
  rw [hk1, hk2] at h
  have := (node_inj h).1
  simp at this

/-- A transport message's components. -/
theorem tmsg_inj {n k msg n' k' a' msg' : Bytes}
    (h : ⟪n, aead(k, n, pub "0", msg)⟫ = ⟪n', aead(k', a', pub "0", msg')⟫) :
    n = n' ∧ k = k' ∧ msg = msg' := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, h2⟩ := this
  rw [haead, haead] at h2
  have h3 := (node_inj h2).2
  simp only [List.cons.injEq, and_true] at h3
  exact ⟨rfl, h3.1, h3.2.2.2⟩

theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

theorem mkMsg {m : Bytes} {tr : ProofTrace} (h1 : m.Publishable tr) (h2 : chanOk m tr) : msgOk m tr := ⟨h1, h2⟩

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)

theorem channel_send_ok : RuleInvF channel_send (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Send σ.m))) (by simp [channel_send])
  simp only [Prem.fact, stateInv_user] at h
  have h : msgOk σ.m tr := h
  refine ⟨by simp [eventInv_mkInstance, channel_send, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [channel_send, List.mem_singleton] at hc
    subst hc
    exact msgOk_later hle h
  · intro o ho
    simp only [channel_send, List.mem_singleton] at ho
    subst ho
    exact (msgOk_later hle h).1⟩

theorem channel_receive_ok : RuleInvF channel_receive (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Receivable σ.m))) (by simp [channel_receive])
  simp only [Prem.fact, stateInv_user] at h
  have h : msgOk σ.m tr := h
  refine ⟨by simp [eventInv_mkInstance, channel_receive, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [channel_receive]⟩⟩
  intro c hc
  simp only [channel_receive, List.mem_singleton] at hc
  subst hc
  exact msgOk_later hle h⟩

theorem disclose_sid_ok : RuleInvF disclose_sid (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionId σ.id σ.h))) (by simp [disclose_sid])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.h.Publishable tr := h
  refine ⟨by simp [eventInv_mkInstance, disclose_sid, ActInv.inv], fun tr' hle _ _ => ⟨by simp [disclose_sid], ?_⟩⟩
  intro o ho
  simp only [disclose_sid, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem static_keygen_ok : RuleInvF static_keygen (fun _ _ => (fun v => ltkL (gx v), Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, static_keygen, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf := (hfresh 0 (by decide)).1
  have hk : labOk fr[0] (ltkL (gx fr[0])) tr' := ⟨hf, h0.1, h0.2.1⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [static_keygen, List.mem_singleton] at hc
    subst hc
    exact ⟨hk, rfl⟩
  · intro o ho
    simp only [static_keygen, List.mem_singleton] at ho
    subst ho
    exact gx_pub hf h0.1⟩

theorem static_reveal_ok : RuleInvF static_reveal (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Pk σ.s (gx σ.s)))) (by simp [static_reveal])
  simp only [Prem.fact, stateInv_user] at h
  have h : labOk σ.s (ltkL (gx σ.s)) tr ∧ gx σ.s = gx σ.s := h
  refine ⟨by simp [eventInv_mkInstance, static_reveal, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [static_reveal], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [static_reveal, List.mem_singleton] at ho
  subst ho
  have h' := labOk_later hle h.1
  exact lab_pub h'.2.1 h'.2.2 ⟨j, hj _ (by simp [static_reveal])⟩⟩

theorem ephemeral_keygen_ok : RuleInvF ephemeral_keygen (fun _ _ => (fun v => ekL (gx v), Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, ephemeral_keygen, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf := (hfresh 0 (by decide)).1
  have hk : labOk fr[0] (ekL (gx fr[0])) tr' := ⟨hf, h0.1, h0.2.1⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [ephemeral_keygen, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hk
    · exact hk
  · intro o ho
    simp only [ephemeral_keygen, List.mem_singleton] at ho
    subst ho
    exact gx_pub hf h0.1⟩

theorem ephemeral_reveal_ok : RuleInvF ephemeral_reveal (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.RevealableEk σ.e))) (by simp [ephemeral_reveal])
  simp only [Prem.fact, stateInv_user] at h
  have h : labOk σ.e (ekL (gx σ.e)) tr := h
  refine ⟨by simp [eventInv_mkInstance, ephemeral_reveal, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [ephemeral_reveal], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [ephemeral_reveal, List.mem_singleton] at ho
  subst ho
  have h' := labOk_later hle h
  exact lab_pub h'.2.1 h'.2.2 ⟨j, hj _ (by simp [ephemeral_reveal])⟩⟩

theorem psk_keygen_ok : RuleInvF psk_keygen (fun _ _ => (fun v => pskL v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, psk_keygen, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [psk_keygen]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf := (hfresh 0 (by decide)).1
  have hk : labOk fr[0] (pskL fr[0]) tr' := ⟨hf, h0.1, h0.2.1⟩
  intro c hc
  simp only [psk_keygen, List.mem_singleton] at hc
  subst hc
  exact hk⟩

theorem psk_reveal_ok : RuleInvF psk_reveal (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Psk σ.psk))) (by simp [psk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  have h : labOk σ.psk (pskL σ.psk) tr := h
  refine ⟨by simp [eventInv_mkInstance, psk_reveal, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [psk_reveal], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [psk_reveal, List.mem_singleton] at ho
  subst ho
  have h' := labOk_later hle h
  exact lab_pub h'.2.1 h'.2.2 ⟨j, hj _ (by simp [psk_reveal])⟩⟩

theorem create_initiator_ok : RuleInvF Create_Initiator (fun σ _ => (fun _ => pskL σ.psk, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Pk σ.ltk σ.me))) (by simp [Create_Initiator])
  have hp := hprems (Prem.persistent (LFact.user (Fact.Psk σ.psk))) (by simp [Create_Initiator])
  simp only [Prem.fact, stateInv_user] at hk hp
  have hk : labOk σ.ltk (ltkL (gx σ.ltk)) tr ∧ σ.me = gx σ.ltk := hk
  have hp : labOk σ.psk (pskL σ.psk) tr := hp
  refine ⟨by simp [eventInv_mkInstance, Create_Initiator, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Create_Initiator]⟩⟩
  have hk' := labOk_later hle hk.1
  have hp' := labOk_later hle hp
  have h0 := lift3 hle (hfr 0 (by decide))
  have hid : idOk fr[0] σ.psk tr' := ⟨h0.1, h0.2.1⟩
  intro c hc
  simp only [Create_Initiator, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hid
  · exact ⟨hid, by simp [allInv, pubInv, hk'.2.1, hp'.2.1], hk'.1⟩⟩

theorem create_responder_ok : RuleInvF Create_Responder (fun σ _ => (fun _ => pskL σ.psk, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.Psk σ.psk))) (by simp [Create_Responder])
  simp only [Prem.fact, stateInv_user] at hp
  have hp : labOk σ.psk (pskL σ.psk) tr := hp
  refine ⟨by simp [eventInv_mkInstance, Create_Responder, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Create_Responder]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hid : idOk fr[0] σ.psk tr' := ⟨h0.1, h0.2.1⟩
  have hp' := labOk_later hle hp
  intro c hc
  simp only [Create_Responder, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hid
  · exact ⟨hid, by simp [allInv, pubInv], hp'⟩⟩

theorem instr_i1_ok : RuleInvF Instrumentation_Initiator_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Initiator_0 σ.id σ.me σ.psk))) (by simp [Instrumentation_Initiator_1])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Initiator_1, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Initiator_1]⟩⟩
  intro c hc
  simp only [Instrumentation_Initiator_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact idOk_later hle h
  · exact isPub_publishable hwf.2.2.2 tr'⟩
theorem instr_i2_ok : RuleInvF Instrumentation_Initiator_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Initiator_1 σ.id σ.me σ.psk))) (by simp [Instrumentation_Initiator_2])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Initiator_2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Initiator_2]⟩⟩
  intro c hc
  simp only [Instrumentation_Initiator_2, List.mem_singleton] at hc
  subst hc
  exact idOk_later hle h⟩
theorem instr_i3_ok : RuleInvF Instrumentation_Initiator_3 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Initiator_2 σ.id σ.e σ.me σ.psk)))
    (by simp [Instrumentation_Initiator_3])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Initiator_3, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Initiator_3]⟩⟩
  intro c hc
  simp only [Instrumentation_Initiator_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact idOk_later hle h
  · exact ⟨pub_publishable _ _, isPub_publishable hwf.2.2.2.2.2 tr'⟩⟩
theorem instr_i4_ok : RuleInvF Instrumentation_Initiator_4 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_Initiator_3 σ.id σ.e σ.me σ.re σ.psk)))
    (by simp [Instrumentation_Initiator_4])
  have h2 := hprems (Prem.linear (LFact.user (Fact.I_Recv σ.id (pub "1") σ.msg))) (by simp [Instrumentation_Initiator_4])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : idOk σ.id σ.psk tr := h1
  have h2 : recvOk σ.id σ.msg tr := h2
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Instrumentation_Initiator_4]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Instrumentation_Initiator_4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · obtain ⟨hi, p, hid, hl⟩ := h2
      refine ⟨hi, ?_⟩
      rw [hl, ← hid.2, h1.2]
    · trivial
  · intro c hc
    simp only [Instrumentation_Initiator_4, List.mem_singleton] at hc
    subst hc
    trivial⟩
theorem instr_r1_ok : RuleInvF Instrumentation_Responder_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Responder_0 σ.id σ.psk))) (by simp [Instrumentation_Responder_1])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Responder_1, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Responder_1]⟩⟩
  intro c hc
  simp only [Instrumentation_Responder_1, List.mem_singleton] at hc
  subst hc
  exact idOk_later hle h⟩

theorem instr_r2_ok : RuleInvF Instrumentation_Responder_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Responder_1 σ.id σ.psk))) (by simp [Instrumentation_Responder_2])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Responder_2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Responder_2]⟩⟩
  intro c hc
  simp only [Instrumentation_Responder_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact idOk_later hle h
  · exact isPub_publishable hwf.2.2.2.2 tr'⟩

theorem instr_r3_ok : RuleInvF Instrumentation_Responder_3 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Responder_2 σ.id σ.re σ.peer σ.psk)))
    (by simp [Instrumentation_Responder_3])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Responder_3, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Responder_3]⟩⟩
  intro c hc
  simp only [Instrumentation_Responder_3, List.mem_singleton] at hc
  subst hc
  exact idOk_later hle h⟩

theorem instr_r4_ok : RuleInvF Instrumentation_Responder_4 (fun σ _ => (fun _ => pskL σ.psk, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_Responder_3 σ.id σ.e σ.re σ.peer σ.psk)))
    (by simp [Instrumentation_Responder_4])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Instrumentation_Responder_4]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Instrumentation_Responder_4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    exact ⟨h0.1, h0.2.1⟩
  · have h0' := lift3 hle h0
    have hm : fr[0].Invariant tr' ∧ fr[0].label tr' = pskL σ.psk := ⟨h0'.1, h0'.2.1⟩
    intro c hc
    simp only [Instrumentation_Responder_4, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact ⟨pub_publishable _ _, hm.1, σ.psk, idOk_later hle h, hm.2⟩⟩

theorem i_recv_ok : RuleInvF I_Recv_from_R (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Recv ⟪σ.n, aead(σ.kr2i, σ.n, pub "0", σ.msg)⟫)))
    (by simp [I_Recv_from_R])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Transport_Initiator σ.id σ.ki2r σ.kr2i))) (by simp [I_Recv_from_R])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : msgOk ⟪σ.n, aead(σ.kr2i, σ.n, pub "0", σ.msg)⟫ tr := h1
  have h2 : allInv [σ.ki2r, σ.kr2i] tr ∧ trOk σ.id σ.ki2r σ.kr2i tr := h2
  refine ⟨by simp [eventInv_mkInstance, I_Recv_from_R, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [I_Recv_from_R]⟩⟩
  intro c hc
  simp only [I_Recv_from_R, List.mem_singleton] at hc
  subst hc
  obtain ⟨ckI, pI, -, hkI, hcI, hidI⟩ := h2.2
  rcases h1.2 σ.n σ.kr2i σ.msg rfl with ⟨ck, hk⟩ | ⟨ck, p, hk, hc, hmi, hml⟩
  · exact (kdf1_ne_kdf2 (hk.symm.trans hkI)).elim
  · have e : ck = ckI := by
      have := (node_inj ((hk2 _).symm.trans (hk.symm.trans (hkI.trans (hk2 _))))).2
      simp only [List.cons.injEq, and_true] at this
      exact this
    subst e
    obtain rfl := ck2_inj hc hcI
    exact recvOk_later hle ⟨hmi, p, hidI, hml⟩⟩
theorem r_recv_ok : RuleInvF R_Recv_from_I (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, R_Recv_from_I, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [R_Recv_from_I]⟩⟩
  intro c hc
  simp only [R_Recv_from_I, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem i_snd_ok : RuleInvF I_Snd_to_R (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.I_Snd σ.id σ.n σ.msg))) (by simp [I_Snd_to_R])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Transport_Initiator σ.id σ.ki2r σ.kr2i))) (by simp [I_Snd_to_R])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.n.Publishable tr ∧ σ.msg.Publishable tr := h1
  have h2 : allInv [σ.ki2r, σ.kr2i] tr ∧ trOk σ.id σ.ki2r σ.kr2i tr := h2
  refine ⟨by simp [eventInv_mkInstance, I_Snd_to_R, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [I_Snd_to_R]⟩⟩
  intro c hc
  simp only [I_Snd_to_R, List.mem_singleton] at hc
  subst hc
  have hn := Bytes.Publishable.mono_fast _ _ _ hle h1.1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle h1.2
  have h2' := allInv_later hle h2.1
  obtain ⟨ck, p, hk1, -, -, -⟩ := h2.2
  refine mkMsg (tuple_pub (by simp) ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hn, aead_pubm (h2' _ (by simp)) hn.1 (pubInv _ _) hm⟩
  · intro n k msg he
    obtain ⟨-, rfl, -⟩ := tmsg_inj he.symm
    exact .inl ⟨ck, hk1⟩⟩
theorem r_snd_ok : RuleInvF R_Snd_to_I (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.R_Snd σ.id σ.n σ.msg))) (by simp [R_Snd_to_I])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Transport_Responder σ.id σ.ki2r σ.kr2i))) (by simp [R_Snd_to_I])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.n.Publishable tr ∧ σ.msg.Invariant tr ∧ ∃ psk, idOk σ.id psk tr ∧ σ.msg.label tr = pskL psk := h1
  have h2 : allInv [σ.ki2r] tr ∧ below σ.kr2i σ.id tr ∧ trOk σ.id σ.ki2r σ.kr2i tr := h2
  refine ⟨by simp [eventInv_mkInstance, R_Snd_to_I, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [R_Snd_to_I]⟩⟩
  intro c hc
  simp only [R_Snd_to_I, List.mem_singleton] at hc
  subst hc
  obtain ⟨hn, hm, psk, hid, hl⟩ := h1
  have hn' := Bytes.Publishable.mono_fast _ _ _ hle hn
  have hm' := Bytes.Invariant.mono_fast _ _ _ hle hm
  have hl' : σ.msg.label tr' = pskL psk := by
    rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hm)]; exact hl
  have hid' := idOk_later hle hid
  obtain ⟨hk, -, hkc⟩ := below_later hle h2.2.1
  obtain ⟨ck, p, -, hk2', hck, hidp⟩ := trOk_later hle h2.2.2
  refine mkMsg (tuple_pub (by simp) ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hn', aead_pub hk hn'.1 (pubInv _ _) hm' (.inl ⟨?_, trivial⟩)⟩
    intro trL _ hc
    have := hkc trL hc
    rw [hid'.2] at this
    rw [hl']
    exact this
  · intro n k msg he
    obtain ⟨-, rfl, rfl⟩ := tmsg_inj he.symm
    exact .inr ⟨ck, p, hk2', hck, hm', by rw [hl', ← hid'.2, hidp.2]⟩⟩
theorem aead_args {k n a m : Bytes} {tr : ProofTrace} (h : aead(k, n, a, m).Publishable tr) :
    k.Invariant tr ∧ n.Invariant tr ∧ a.Invariant tr ∧ m.Invariant tr := by
  have hi := h.1
  rw [haead, node_Invariant] at hi
  exact ⟨hi.1 k (by simp), hi.1 n (by simp), hi.1 a (by simp), hi.1 m (by simp)⟩

theorem allInv_of {xs : List Bytes} {tr : ProofTrace} (h : ∀ x ∈ xs, x.Invariant tr) : allInv xs tr := h

theorem mkHSI0 {id hash ck s psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck, s, psk] tr) (h3 : isFresh s = true) :
    FactInv.inv (Fact.HandshakeState_Initiator_0 id hash ck s psk) tr := ⟨h0, h1, h2, h3⟩
theorem mkHSI1 {id hash ck k e s psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck, k, e, s, psk] tr) (h3 : isFresh s = true) (h4 : ck1 ck psk) :
    FactInv.inv (Fact.HandshakeState_Initiator_1 id hash ck k e s psk) tr := ⟨h0, h1, h2, h3, h4⟩
theorem mkHSI2 {id hash ck k e re s psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck, k, e, re, s, psk] tr) (h4 : ck2 ck psk) :
    FactInv.inv (Fact.HandshakeState_Initiator_2 id hash ck k e re s psk) tr := ⟨h0, h1, h2, h4⟩
theorem mkHSR0 {id hash ck psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck] tr) (h3 : labOk psk (pskL psk) tr) : FactInv.inv (Fact.HandshakeState_Responder_0 id hash ck psk) tr :=
  ⟨h0, h1, h2, h3⟩
theorem mkHSR1 {id hash ck k re rs psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [k, re, rs, psk] tr) (h3 : below ck id tr) (h4 : ck1 ck psk) :
    FactInv.inv (Fact.HandshakeState_Responder_1 id hash ck k re rs psk) tr := ⟨h0, h1, h2, h3, h4⟩
theorem mkHSR2 {id hash ck k e re rs psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [k, e, re, rs, psk] tr) (h3 : below ck id tr) (h4 : ck2 ck psk) :
    FactInv.inv (Fact.HandshakeState_Responder_2 id hash ck k e re rs psk) tr := ⟨h0, h1, h2, h3, h4⟩
theorem mkSend {m : Bytes} {tr : ProofTrace} (h : msgOk m tr) : FactInv.inv (Fact.Send m) tr := h

theorem init_hs_i_ok : RuleInvF Init_Handshake_Initiator (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Init_Handshake_Initiator σ.id σ.prologue σ.s σ.psk)))
    (by simp [Init_Handshake_Initiator])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr ∧ allInv [σ.prologue, σ.s, σ.psk] tr ∧ isFresh σ.s = true := h
  refine ⟨by simp [eventInv_mkInstance, Init_Handshake_Initiator, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Init_Handshake_Initiator]⟩⟩
  intro c hc
  simp only [Init_Handshake_Initiator, List.mem_singleton] at hc
  subst hc
  have h' := allInv_later hle h.2.1
  have hpro := h' σ.prologue (by simp)
  have hs := h' σ.s (by simp)
  have hp := h' σ.psk (by simp)
  exact mkHSI0 (idOk_later hle h.1) (hPub (by inv_tac)) (by simp [allInv, pubInv, hs, hp]) h.2.2⟩

theorem init_hs_r_ok : RuleInvF Init_Handshake_Responder (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Init_Handshake_Responder σ.id σ.prologue σ.psk)))
    (by simp [Init_Handshake_Responder])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr ∧ allInv [σ.prologue] tr ∧ labOk σ.psk (pskL σ.psk) tr := h
  refine ⟨by simp [eventInv_mkInstance, Init_Handshake_Responder, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Init_Handshake_Responder]⟩⟩
  intro c hc
  simp only [Init_Handshake_Responder, List.mem_singleton] at hc
  subst hc
  have hpro := allInv_later hle h.2.1 σ.prologue (by simp)
  exact ⟨idOk_later hle h.1, hPub (by inv_tac), by simp [allInv, pubInv], labOk_later hle h.2.2⟩⟩

set_option maxHeartbeats 4500000 in
theorem snd1_ok : RuleInvF Handshake_Initiator_Snd_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_0 σ.id σ.hash σ.ck σ.s σ.psk)))
    (by simp [Handshake_Initiator_Snd_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Handshake_Snd_1 σ.id σ.payload))) (by simp [Handshake_Initiator_Snd_1])
  have h3 := hprems (Prem.linear (LFact.user (Fact.Ek σ.e0))) (by simp [Handshake_Initiator_Snd_1])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.ck, σ.s, σ.psk] tr ∧ isFresh σ.s = true := h1
  have h2 : σ.payload.Publishable tr := h2
  have h3 : labOk σ.e0 (ekL (gx σ.e0)) tr := h3
  refine ⟨by simp [eventInv_mkInstance, Handshake_Initiator_Snd_1, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hid := idOk_later hle h1.1
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.2.1).1
  have h1' := allInv_later hle h1.2.2.1
  have hck := h1' σ.ck (by simp)
  have hs := h1' σ.s (by simp)
  have hpsk := h1' σ.psk (by simp)
  have hpay := Bytes.Publishable.mono_fast _ _ _ hle h2
  have hpayi := hpay.1
  have he := labOk_later hle h3
  have he0 := he.2.1
  have hge := gx_pub he.1 he.2.1
  have hgei := hge.1
  have hgs := gx_pub h1.2.2.2 hs
  have hgsi := hgs.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Handshake_Initiator_Snd_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · trivial
    · refine mkHSI1 hid (hPub ?_) (allInv_of ?_) h1.2.2.2 ⟨_, rfl⟩
      · inv_tac
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> inv_tac
    · refine mkSend (mkMsg (tuple_pub (by simp) ?_) ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨hge, aead_pubm ?_ (pubInv _ _) ?_ hgs, aead_pubm ?_ (pubInv _ _) ?_ hpay⟩ <;> inv_tac
      · intro n k msg he
        rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl, haead] at he
        have := (node_inj (he.trans (tuple_cons sig_known rfl _ _ _))).2
        simp only [List.cons.injEq, and_true] at this
        (try dsimp only [Handshake_Initiator_Snd_1.c4, Handshake_Initiator_Snd_1.c9, Handshake_Initiator_Snd_1.ck2, Handshake_Initiator_Snd_1.ck7, Handshake_Initiator_Snd_1.hash1, Handshake_Initiator_Snd_1.hash10, Handshake_Initiator_Snd_1.hash5, Handshake_Initiator_Snd_1.hash6, Handshake_Initiator_Snd_1.k3, Handshake_Initiator_Snd_1.k8] at this; rw [tuple_cons sig_known rfl] at this)
        have := (node_inj (this.2.trans (haead _))).1
        simp at this
  · intro o ho
    simp [Handshake_Initiator_Snd_1] at ho⟩

set_option maxHeartbeats 3000000 in
theorem recv2_ok : RuleInvF Handshake_Initiator_Recv_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_1 σ.id σ.hash σ.ck σ.k σ.e σ.s σ.psk)))
    (by simp [Handshake_Initiator_Recv_2])
  have h2 := hprems _ (List.getElem_mem (l := Handshake_Initiator_Recv_2.prems σ fr) (n := 1)
    (by simp [Handshake_Initiator_Recv_2]))
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Handshake_Initiator_Recv_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact,
    stateInv_user] at h2
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.ck, σ.k, σ.e, σ.s, σ.psk] tr ∧
    isFresh σ.s = true ∧ ck1 σ.ck σ.psk := h1
  refine ⟨by simp [eventInv_mkInstance, Handshake_Initiator_Recv_2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Handshake_Initiator_Recv_2]⟩⟩
  have hid := idOk_later hle h1.1
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.2.1).1
  have h1' := allInv_later hle h1.2.2.1
  have hck := h1' σ.ck (by simp)
  have hk := h1' σ.k (by simp)
  have he := h1' σ.e (by simp)
  have hs := h1' σ.s (by simp)
  have hpsk := h1' σ.psk (by simp)
  have h2' := Bytes.Publishable.mono_fast _ _ _ hle (show msgOk _ tr from h2).1
  have hm := tuple_args_publishable sig_known rfl h2' (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨hre, hc8⟩ := hm
  have hrei := hre.1
  have hc8i := hc8.1
  intro c hc
  simp only [Handshake_Initiator_Recv_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · trivial
  · refine mkHSI2 hid (hPub ?_) (allInv_of ?_) ⟨σ.ck, _, _, _, h1.2.2.2.2, rfl⟩
    · inv_tac
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> inv_tac
  · trivial⟩

theorem itrans_ok : RuleInvF Initiator_to_transport_mode (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s
    σ.psk))) (by simp [Initiator_to_transport_mode])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.ck, σ.k, σ.e, gx σ.re, σ.s, σ.psk] tr ∧
    ck2 σ.ck σ.psk := h1
  refine ⟨by simp [eventInv_mkInstance, Initiator_to_transport_mode, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Initiator_to_transport_mode]⟩⟩
  have hck := allInv_later hle h1.2.2.1 σ.ck (by simp)
  intro c hc
  simp only [Initiator_to_transport_mode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨allInv_of (by simp [k1Inv hck, k2Inv hck]), σ.ck, σ.psk, rfl, rfl, h1.2.2.2, idOk_later hle h1.1⟩
  · exact Bytes.Publishable.mono_fast _ _ _ hle h1.2.1⟩

set_option maxHeartbeats 12000000 in
theorem recv1_ok : RuleInvF Handshake_Responder_Recv_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_0 σ.id σ.hash σ.ck σ.psk)))
    (by simp [Handshake_Responder_Recv_1])
  have h2 := hprems _ (List.getElem_mem (l := Handshake_Responder_Recv_1.prems σ fr) (n := 1)
    (by simp [Handshake_Responder_Recv_1]))
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Handshake_Responder_Recv_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact,
    stateInv_user] at h2
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.ck] tr ∧ labOk σ.psk (pskL σ.psk) tr := h1
  refine ⟨by simp [eventInv_mkInstance, Handshake_Responder_Recv_1, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Handshake_Responder_Recv_1]⟩⟩
  have hid := idOk_later hle h1.1
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.2.1).1
  have hck := allInv_later hle h1.2.2.1 σ.ck (by simp)
  have hp := labOk_later hle h1.2.2.2
  have hpsk := hp.2.1
  have h2' := Bytes.Publishable.mono_fast _ _ _ hle (show msgOk _ tr from h2).1
  have hm := tuple_args_publishable sig_known rfl h2' (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨hre, hc5, hc10⟩ := hm
  have hrei := hre.1
  have hc5i := hc5.1
  have hc10i := hc10.1
  have hrs := (aead_args hc5).2.2.2
  intro c hc
  simp only [Handshake_Responder_Recv_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · refine mkHSR1 hid (hPub ?_) (allInv_of ?_) ⟨?_, hid.1, ?_⟩ ⟨_, rfl⟩
    · inv_tac
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> inv_tac
    · inv_tac
    · intro trL hc
      have := (k2_corrupt hc).2
      rw [hp.2.2] at this
      rw [hid.2]
      exact this
  · trivial⟩

set_option maxHeartbeats 3000000 in
theorem snd2_ok : RuleInvF Handshake_Responder_Snd_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_1 σ.id σ.hash σ.ck σ.k (gx σ.re) (gx σ.rs)
    σ.psk))) (by simp [Handshake_Responder_Snd_2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Handshake_Snd_2 σ.id σ.payload))) (by simp [Handshake_Responder_Snd_2])
  have h3 := hprems (Prem.linear (LFact.user (Fact.Ek σ.e0))) (by simp [Handshake_Responder_Snd_2])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.k, gx σ.re, gx σ.rs, σ.psk] tr ∧
    below σ.ck σ.id tr ∧ ck1 σ.ck σ.psk := h1
  have h2 : σ.payload.Publishable tr := h2
  have h3 : labOk σ.e0 (ekL (gx σ.e0)) tr := h3
  refine ⟨by simp [eventInv_mkInstance, Handshake_Responder_Snd_2, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hid := idOk_later hle h1.1
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.2.1).1
  have h1' := allInv_later hle h1.2.2.1
  have hk := h1' σ.k (by simp)
  have hre : (pub "g" ^ₜ (σ.re)).Invariant tr' := h1' (gx σ.re) (by simp)
  have hrs : (pub "g" ^ₜ (σ.rs)).Invariant tr' := h1' (gx σ.rs) (by simp)
  have hpsk := h1' σ.psk (by simp)
  obtain ⟨hck, -, hckc⟩ := below_later hle h1.2.2.2.1
  have hpay := Bytes.Publishable.mono_fast _ _ _ hle h2
  have hpayi := hpay.1
  have he := labOk_later hle h3
  have he0 := he.2.1
  have hge := gx_pub he.1 he.2.1
  have hgei := hge.1
  refine ⟨?_, by simp [Handshake_Responder_Snd_2]⟩
  intro c hc
  simp only [Handshake_Responder_Snd_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · trivial
  · refine mkHSR2 hid (hPub ?_) (allInv_of ?_) ⟨?_, hid.1, ?_⟩ ⟨σ.ck, _, _, _, h1.2.2.2.2, rfl⟩
    · inv_tac
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> inv_tac
    · inv_tac
    · intro trL hc
      exact hckc trL (k1_corrupt (k1_corrupt (k1_corrupt hc).1).1).1
  · refine mkSend (mkMsg (tuple_pub (by simp) ?_) ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨hge, aead_pubm ?_ (pubInv _ _) ?_ hpay⟩ <;> inv_tac
    · intro n k msg heq
      have := tuple_inj sig_known rfl (by simp) heq
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, h3⟩ := this
      (rw [haead] at h3; try dsimp only [Handshake_Responder_Snd_2.c8, Handshake_Responder_Snd_2.ck2, Handshake_Responder_Snd_2.ck4, Handshake_Responder_Snd_2.ck6, Handshake_Responder_Snd_2.hash1, Handshake_Responder_Snd_2.hash9, Handshake_Responder_Snd_2.k7] at h3; rw [haead] at h3)
      try rw [haead] at h3
      have h4 := (node_inj h3).2
      simp only [List.cons.injEq, and_true] at h4
      rw [eh] at h4
      exact (pub_ne_node h4.2.2.1.symm).elim⟩

theorem rtrans_ok : RuleInvF Responder_to_transport_mode (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re)
    (gx σ.rs) σ.psk))) (by simp [Responder_to_transport_mode])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.k, σ.e, gx σ.re, gx σ.rs, σ.psk] tr ∧
    below σ.ck σ.id tr ∧ ck2 σ.ck σ.psk := h1
  refine ⟨by simp [eventInv_mkInstance, Responder_to_transport_mode, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Responder_to_transport_mode]⟩⟩
  obtain ⟨hck, hidi, hckc⟩ := below_later hle h1.2.2.2.1
  intro c hc
  simp only [Responder_to_transport_mode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨allInv_of (by simp [k1Inv hck]), ⟨k2Inv hck, hidi, fun trL h => hckc trL (k2_corrupt' h)⟩,
      σ.ck, σ.psk, rfl, rfl, h1.2.2.2.2, idOk_later hle h1.1⟩
  · exact Bytes.Publishable.mono_fast _ _ _ hle h1.2.1⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_hs_i_ok⟩
  · exact ⟨_, snd1_ok⟩
  · exact ⟨_, recv2_ok⟩
  · exact ⟨_, itrans_ok⟩
  · exact ⟨_, init_hs_r_ok⟩
  · exact ⟨_, recv1_ok⟩
  · exact ⟨_, snd2_ok⟩
  · exact ⟨_, rtrans_ok⟩
  · exact ⟨_, i_recv_ok⟩
  · exact ⟨_, r_recv_ok⟩
  · exact ⟨_, i_snd_ok⟩
  · exact ⟨_, r_snd_ok⟩
  · exact ⟨_, channel_send_ok⟩
  · exact ⟨_, channel_receive_ok⟩
  · exact ⟨_, disclose_sid_ok⟩
  · exact ⟨_, static_keygen_ok⟩
  · exact ⟨_, static_reveal_ok⟩
  · exact ⟨_, ephemeral_keygen_ok⟩
  · exact ⟨_, ephemeral_reveal_ok⟩
  · exact ⟨_, psk_keygen_ok⟩
  · exact ⟨_, psk_reveal_ok⟩
  · exact ⟨_, create_initiator_ok⟩
  · exact ⟨_, instr_i1_ok⟩
  · exact ⟨_, instr_i2_ok⟩
  · exact ⟨_, instr_i3_ok⟩
  · exact ⟨_, instr_i4_ok⟩
  · exact ⟨_, create_responder_ok⟩
  · exact ⟨_, instr_r1_ok⟩
  · exact ⟨_, instr_r2_ok⟩
  · exact ⟨_, instr_r3_ok⟩
  · exact ⟨_, instr_r4_ok⟩

/-! ## The lemmas -/

/-- The responder's secret is known only once its pre-shared key was revealed. -/
theorem resp_secret {tr : ExecTrace} (h : tr.Reachable transition) {msg e re peer psk : Bytes} {claim : Nat}
    (hc : ActionAt tr claim (LAction.user (Action.Secret_INpsk1_4_Responder e re peer psk msg))) :
    (¬∃ attack, ActionAt tr attack (LAction.K msg : LAction Action)) ∨
      ∃ reveal, ActionAt tr reveal (LAction.user (Action.RevealPsk psk)) := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨-, -, -, hmi, hml⟩ := act_inv hinv hc
  by_cases hK : ∃ attack, ActionAt trP.erase attack (LAction.K msg : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hmj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hmj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
      hml] at hcj
    exact hcj
  · exact .inl hK

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e re peer psk claim hc
  exact resp_secret h hc

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_rs_AnyTime_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_rs_AnyTime_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e re peer psk claim hc
  rcases resp_secret h hc with h1 | h1
  · exact .inl h1
  · exact .inr (.inr h1)

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_re_AnyTime_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_re_AnyTime_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e re peer psk claim hc
  rcases resp_secret h hc with h1 | h1
  · exact .inl h1
  · exact .inr (.inr h1)

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e re peer psk claim hc
  rcases resp_secret h hc with h1 | h1
  · exact .inl h1
  · exact .inr (.inr h1)

/-- The initiator's received secret is known only once its pre-shared key was revealed. -/
theorem init_secret {tr : ExecTrace} (h : tr.Reachable transition) {msg e me re psk : Bytes} {claim : Nat}
    (hc : ActionAt tr claim (LAction.user (Action.Secret_INpsk1_4_Initiator e me re psk msg))) :
    (¬∃ attack, ActionAt tr attack (LAction.K msg : LAction Action)) ∨
      ∃ reveal, ActionAt tr reveal (LAction.user (Action.RevealPsk psk)) := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨-, -, -, hmi, hml⟩ := act_inv hinv hc
  by_cases hK : ∃ attack, ActionAt trP.erase attack (LAction.K msg : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hmj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hmj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
      hml] at hcj
    exact hcj
  · exact .inl hK

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e me re psk claim hc
  exact init_secret h hc

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_re_AnyTime_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_re_AnyTime_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e me re psk claim hc
  rcases init_secret h hc with h1 | h1
  · exact .inl h1
  · exact .inr (.inr h1)

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e me re psk claim hc
  rcases init_secret h hc with h1 | h1
  · exact .inl h1
  · exact .inr (.inr h1)

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_psk_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_psk_AnyTime_end := by
  intro tr h _ _ msg e me re psk claim hc
  rcases init_secret h hc with h1 | h1
  · exact .inl h1
  · exact .inr (.inr h1)

end secrecy_4_passive_INpsk1
