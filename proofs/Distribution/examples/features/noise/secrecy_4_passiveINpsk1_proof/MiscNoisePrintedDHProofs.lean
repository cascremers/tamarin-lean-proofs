/- Adapted from `Distribution/examples/features/noise/secrecy_4_passiveINpsk1/NoiseINpsk1DHProofs.lean`: the same proofs, of the lemmas of
   `examples/features/noise/secrecy_4_passiveINpsk1_proof.spthy` (Tamarin's printed proof of the
   theory), whose module `MiscNoisePrinted` has the original's rules. -/
/-
  The six lemmas of
  `examples/features/noise/secrecy_4_passiveINpsk1.spthy` whose conditions do not include
  `RevealPsk(psk)` (`Secrecy_INpsk1_4_for_{Responder,Initiator}_unless_active_or_reveal_…_end` with the
  reveals of `e`, `re`, `rs`, `s`), proven with DyLean's methodology, without hypotheses. The
  lemmas with `RevealPsk` are in `NoiseINpsk1Proofs`, whose labels and invariant this file extends.

  The responder's secret gets the label `secL id psk`: its pre-shared key's, met with `respDH id`,
  which is corrupt once a stored `HandshakeState_Responder_2` of its session `id` has a corrupt
  Diffie-Hellman part `dhL` (`ee` and `se`: its ephemeral or the peer's ephemeral, and the peer's
  static key or its ephemeral). The label reads stored entries, which keeps it fixed while the
  handshake's values are not yet known when the secret is created. The invariant adds:
  - `hsOk`: a first handshake message on the channel carries an honest ephemeral and encrypts an
    honest static key (the adversary is passive), so the responder's peer values `re`, `rs` are
    honest keys (`peerOk`);
  - the responder's final chaining key `ck`: `kdf2(ck)` is corrupt only once `dhL` is (the chain
    `ck2`, `ck4`, `ck6` mixes `re^e` and `rs^e`; `dh_corrupt`), and the shapes `ckR`, `ckI` of
    both sides' final chaining keys;
  - transport states and received secrets name the stored handshake state they come from (`RuleInvP`).
  At lemma level, a shared chaining key gives the peers' keys (`ck_match`: `k1_inj` and the
  Diffie-Hellman equation `dh2`), and the uniqueness of a session's handshake chain (Tamarin's
  injective facts: a fresh `id`, linear handshake states; `*_same`, `*_unique`) links the claim's
  values to that handshake state (`resp_chain`, `init_chain`).
-/
import Distribution.examples.features.noise.secrecy_4_passiveINpsk1_proof.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal
import TamarinDyLean.ProtocolProofs.TraceInvP
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

/- Proof search treats `app`, the normalising constructor, as opaque: comparing two message terms never runs the normaliser, so `assumption` and `apply` fail
    or succeed at once where they used to unfold `app` and the Diffie-Hellman normaliser (the
    file's own hypothesis matcher is gone). The kernel, which checks the proofs, is unaffected. -/
attribute [local irreducible] Tamarin.app

namespace secrecy_4_passive_INpsk1

namespace DH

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

/-- The Diffie-Hellman part of a responder's transport key: `ee` (its ephemeral `E` and the
    initiator's `RE`) and `se` (the initiator's static `RS` and `E`). -/
def dhL (E RE RS : Bytes) : Label := ((ekL E).join (ekL RE)).meet ((ltkL RS).join (ekL E))

/-- A stored responder handshake state of `id` whose Diffie-Hellman part is corrupt. -/
def respDH (id : Bytes) : Label where
  IsCorrupt tr := ∃ i hash ck k e re rs p, (tr.at? i : Option (StE Fact)) =
    some ⟨LFact.user (Fact.HandshakeState_Responder_2 id hash ck k e re rs p)⟩ ∧ (dhL (gx e) re rs).IsCorrupt tr
  isCorrupt_mono tr1 tr2 hle := fun ⟨i, hash, ck, k, e, re, rs, p, hi, hc⟩ =>
    ⟨i, hash, ck, k, e, re, rs, p, by
      have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle; rw [hi] at this; exact this,
      (dhL _ _ _).isCorrupt_mono _ _ hle hc⟩

/-- The label of a responder's secret: its pre-shared key's, met with its handshake's
    Diffie-Hellman part. -/
def secL (id psk : Bytes) : Label := (pskL psk).meet (respDH id)

/-- A stored fact. -/
def stored (tr : ExecTrace) (f : Fact) : Prop := ∃ i, (tr.at? i : Option (StE Fact)) = some ⟨LFact.user f⟩

theorem stored_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {f : Fact} (h : stored tr1 f) : stored tr2 f := by
  obtain ⟨i, hi⟩ := h
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, this⟩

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
    (∃ ck, k = kdf1(ck)) ∨ (∃ ck p idR, k = kdf2(ck) ∧ ck2 ck p ∧ msg.Invariant tr ∧ msg.label tr = secL idR p ∧
      ∃ hash kk e re rs p', stored tr.erase (Fact.HandshakeState_Responder_2 idR hash ck kk e re rs p'))

theorem chanOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanOk m tr1) : chanOk m tr2 := by
  intro n k msg hm
  rcases h n k msg hm with h | ⟨ck, p, idR, hk, hc, hi, hl, hash, kk, e, re, rs, p', hs⟩
  · exact .inl h
  · exact .inr ⟨ck, p, idR, hk, hc, Bytes.Invariant.mono_fast _ _ _ hle hi,
      by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl,
      hash, kk, e, re, rs, p', stored_later (Trace.erase.mono _ _ hle) hs⟩

/-- The first handshake message `<g^x, c4, c9>` on the channel: `x` is an honest ephemeral, and `c4`
    encrypts an honest static key `g^y` (the adversary is passive). -/
def hsOk (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ X c4 c9, m = ⟪X, c4, c9⟫ → ∃ x, X = gx x ∧ labOk x (ekL X) tr ∧
    ∀ k n a Y, c4 = aead(k, n, a, Y) → ∃ y, Y = gx y ∧ labOk y (ltkL Y) tr

theorem hsOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : hsOk m tr1) : hsOk m tr2 :=
  fun X c4 c9 hm =>
    let ⟨x, h1, h2, h3⟩ := h X c4 c9 hm
    ⟨x, h1, labOk_later hle h2, fun k n a Y hc => let ⟨y, e, hy⟩ := h3 k n a Y hc; ⟨y, e, labOk_later hle hy⟩⟩

/-- A channel message. -/
def msgOk (m : Bytes) (tr : ProofTrace) : Prop := m.Publishable tr ∧ chanOk m tr ∧ hsOk m tr

theorem msgOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : msgOk m tr1) : msgOk m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, chanOk_later hle h.2.1, hsOk_later hle h.2.2⟩

/-- The initiator's final chaining key, with the responder's ephemeral `re`, its ephemeral `e` and
    static `s`. -/
def ckI (ck psk e re s : Bytes) : Prop :=
  ∃ c1, ck1 c1 psk ∧ ck = kdf1(⟪kdf1(⟪kdf1(⟪c1, re⟫), re ^ₜ e⟫), re ^ₜ s⟫)

/-- The responder's final chaining key, with its ephemeral `e` and the initiator's `re`, `rs`. -/
def ckR (ck psk e re rs : Bytes) : Prop :=
  ∃ c1, ck1 c1 psk ∧ ck = kdf1(⟪kdf1(⟪kdf1(⟪c1, gx e⟫), re ^ₜ e⟫), rs ^ₜ e⟫)

/-- The responder's peer values: an honest ephemeral and an honest static key. -/
def peerOk (re rs : Bytes) (tr : ProofTrace) : Prop :=
  ∃ a b, re = gx a ∧ rs = gx b ∧ labOk a (ekL re) tr ∧ labOk b (ltkL rs) tr

theorem peerOk_later {re rs : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : peerOk re rs tr1) :
    peerOk re rs tr2 :=
  let ⟨a, b, h1, h2, h3, h4⟩ := h; ⟨a, b, h1, h2, labOk_later hle h3, labOk_later hle h4⟩

/-- `x` is corrupt only once `L` is (stated on later traces). -/
def corruptTo (x : Bytes) (L : Label) (tr : ProofTrace) : Prop :=
  x.Invariant tr ∧ ∀ trL, (x.label tr).IsCorrupt trL → L.IsCorrupt trL

theorem corruptTo_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : corruptTo x L tr1) :
    corruptTo x L tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

theorem labEq_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hi : x.Invariant tr1)
    (h : x.label tr1 = L) : x.label tr2 = L := by
  rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact h

/-- A session's transport key `kdf2(ck)` (and `kdf1(ck)`) after its pre-shared key. -/
def trOk (id k1 k2 : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ck p, k1 = kdf1(ck) ∧ k2 = kdf2(ck) ∧ ck2 ck p ∧ idOk id p tr

theorem trOk_later {id k1 k2 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : trOk id k1 k2 tr1) :
    trOk id k1 k2 tr2 := by
  obtain ⟨ck, p, h1, h2, h3, h4⟩ := h
  exact ⟨ck, p, h1, h2, h3, idOk_later hle h4⟩

/-- A received transport secret has the label of the session's pre-shared key. -/
def recvOk (id m : Bytes) (tr : ProofTrace) : Prop :=
  m.Invariant tr ∧ ∃ p, idOk id p tr ∧ ∃ idR ck, m.label tr = secL idR p ∧
    (∃ hash kk e re rs p', stored tr.erase (Fact.HandshakeState_Responder_2 idR hash ck kk e re rs p')) ∧
    (∃ hash kk e re s p', stored tr.erase (Fact.HandshakeState_Initiator_2 id hash ck kk e re s p'))

theorem recvOk_later {id m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : recvOk id m tr1) : recvOk id m tr2 := by
  obtain ⟨hi, p, hid, idR, ck, hl, ⟨a1, a2, a3, a4, a5, a6, h1⟩, ⟨b1, b2, b3, b4, b5, b6, h2⟩⟩ := h
  have he := Trace.erase.mono _ _ hle
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hi, p, idOk_later hle hid, idR, ck, labEq_later hle hi hl,
    ⟨a1, a2, a3, a4, a5, a6, stored_later he h1⟩, ⟨b1, b2, b3, b4, b5, b6, stored_later he h2⟩⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Init_Handshake_Initiator id pro s psk => idOk id psk tr ∧ allInv [pro, s, psk] tr ∧ isFresh s = true ∧
        s.label tr = ltkL (gx s)
    | .HandshakeState_Initiator_0 id hash ck s psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck, s, psk] tr ∧ isFresh s = true ∧ s.label tr = ltkL (gx s)
    | .HandshakeState_Initiator_1 id hash ck k e s psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck, k, e, s, psk] tr ∧ isFresh s = true ∧ ck1 ck psk ∧
          s.label tr = ltkL (gx s) ∧ isFresh e = true
    | .HandshakeState_Initiator_2 id hash ck k e re s psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [ck, k, e, re, s, psk] tr ∧ ck2 ck psk ∧
          isFresh e = true ∧ isFresh s = true ∧ ckI ck psk e re s
    | .Transport_Initiator id k1 k2 => allInv [k1, k2] tr ∧ trOk id k1 k2 tr ∧
        ∃ hash ck k e re s p, stored tr.erase (Fact.HandshakeState_Initiator_2 id hash ck k e re s p) ∧ k2 = kdf2(ck)
    | .SessionId _ h => h.Publishable tr
    | .Handshake_Snd_1 _ p => p.Publishable tr
    | .Handshake_Snd_2 _ p => p.Publishable tr
    | .I_Snd _ n m => n.Publishable tr ∧ m.Publishable tr
    | .R_Snd id n m => n.Publishable tr ∧ m.Invariant tr ∧ ∃ psk, idOk id psk tr ∧ m.label tr = secL id psk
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
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [k, re, rs, psk] tr ∧ below ck id tr ∧ ck1 ck psk ∧
          peerOk re rs tr
    | .HandshakeState_Responder_2 id hash ck k e re rs psk =>
        idOk id psk tr ∧ hash.Publishable tr ∧ allInv [k, e, re, rs, psk] tr ∧ below ck id tr ∧ ck2 ck psk ∧
          labOk e (ekL (gx e)) tr ∧ peerOk re rs tr ∧ corruptTo kdf2(ck) (dhL (gx e) re rs) tr ∧ ckR ck psk e re rs
    | .Transport_Responder id k1 k2 => allInv [k1] tr ∧ below k2 id tr ∧ trOk id k1 k2 tr ∧
        ∃ hash ck k e re rs p, stored tr.erase (Fact.HandshakeState_Responder_2 id hash ck k e re rs p) ∧
          k2 = kdf2(ck) ∧ corruptTo k2 (dhL (gx e) re rs) tr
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
    | Init_Handshake_Initiator id pro s psk =>
      exact ⟨idOk_later hle h.1, allInv_later hle h.2.1, h.2.2.1, labEq_later hle (h.2.1 s (by simp)) h.2.2.2⟩
    | HandshakeState_Initiator_0 id hash ck s psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1, h.2.2.2.1,
        labEq_later hle (h.2.2.1 s (by simp)) h.2.2.2.2⟩
    | HandshakeState_Initiator_1 id hash ck k e s psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.1, labEq_later hle (h.2.2.1 s (by simp)) h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    | HandshakeState_Initiator_2 id hash ck k e re s psk =>
      exact ⟨idOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1, allInv_later hle h.2.2.1, h.2.2.2⟩
    | Transport_Initiator id k1 k2 =>
      obtain ⟨h1, h2, hash, ck, k, e, re, s, p, hs, hk⟩ := h
      exact ⟨allInv_later hle h1, trOk_later hle h2, hash, ck, k, e, re, s, p,
        stored_later (Trace.erase.mono _ _ hle) hs, hk⟩
    | SessionId _ h' => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Handshake_Snd_1 _ p => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Handshake_Snd_2 _ p => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | I_Snd _ n m => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | R_Snd id n m =>
      obtain ⟨hn, hm, psk, hid, hl⟩ := h
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hn, Bytes.Invariant.mono_fast _ _ _ hle hm, psk,
        idOk_later hle hid, labEq_later hle hm hl⟩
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
        below_later hle h.2.2.2.1, h.2.2.2.2.1, peerOk_later hle h.2.2.2.2.2⟩
    | HandshakeState_Responder_2 id hash ck k e re rs psk =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      exact ⟨idOk_later hle h1, Bytes.Publishable.mono_fast _ _ _ hle h2, allInv_later hle h3,
        below_later hle h4, h5, labOk_later hle h6, peerOk_later hle h7, corruptTo_later hle h8, h9⟩
    | Transport_Responder id k1 k2 =>
      obtain ⟨h1, h2, h3, hash, ck, k, e, re, rs, p, hs, hk, hc⟩ := h
      exact ⟨allInv_later hle h1, below_later hle h2, trOk_later hle h3, hash, ck, k, e, re, rs, p,
        stored_later (Trace.erase.mono _ _ hle) hs, hk, corruptTo_later hle hc⟩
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
    | .Secret_INpsk1_4_Responder e re peer psk msg => msg.Invariant tr ∧ ∃ id, msg.label tr = secL id psk ∧
        stored tr.erase (Fact.St_Responder_3 id e re peer psk)
    | .Secret_INpsk1_4_Initiator e me re psk msg => msg.Invariant tr ∧ ∃ id p idR ck, msg.label tr = secL idR p ∧
        stored tr.erase (Fact.St_Initiator_3 id e me re psk) ∧
        (∃ hash kk e' re' rs p', stored tr.erase (Fact.HandshakeState_Responder_2 idR hash ck kk e' re' rs p')) ∧
        (∃ hash kk e' re' s p', stored tr.erase (Fact.HandshakeState_Initiator_2 id hash ck kk e' re' s p'))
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

theorem mkMsg {m : Bytes} {tr : ProofTrace} (h1 : m.Publishable tr) (h2 : chanOk m tr) (h3 : hsOk m tr) :
    msgOk m tr := ⟨h1, h2, h3⟩


/-- A message `<n, aead(...)>` is not a first handshake message. -/
theorem hsOk_two {n k a b m : Bytes} {tr : ProofTrace} : hsOk ⟪n, aead(k, a, b, m)⟫ tr := by
  intro X c4 c9 he
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl, tuple_cons sig_known rfl] at he
  have h2 := (node_inj he).2
  simp only [List.cons.injEq, and_true] at h2
  have h3 := h2.2
  simp only [tuple] at h3
  rw [haead] at h3
  exact absurd (node_inj h3).1 (by decide)

/-! ### Diffie-Hellman equations (as in `Distribution/examples/wireguard/wireguard/WireguardSecrecyProofs.lean`) -/

/-- A Diffie-Hellman atom: a fresh value. -/
def DA (x : Bytes) : Prop := dhFactors x = [(x, 1)] ∧ x ≠ node "one" []

theorem da_fresh {x : Bytes} (h : isFresh x = true) : DA x :=
  ⟨dhFactors_of_none (view_fresh h), ne_one_of_view (view_fresh h)⟩

theorem gxe {z : Bytes} (h : DA z) : pub "g" ^ₜ z = node "exp" [pub "g", z] := by
  rw [ex]; exact mkExp_atom (bytes_disjoint.app_lit _) h.2

theorem fw2 {p q : Bytes} (hp : DA p) (hq : DA q) (z : Bytes) :
    fw (dhFactors (mkMult [p, q])) z = (if p = z then 1 else 0) + (if q = z then 1 else 0) := by
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hp.1,
    fw_atomic hq.1]

theorem mult_ne_one {p q : Bytes} (hp : DA p) (hq : DA q) : mkMult [p, q] ≠ node "one" [] :=
  ne_one_of_fw (a := p) (by rw [fw2 hp hq]; by_cases e : q = p <;> simp [e])

theorem dhe {a b : Bytes} (ha : DA a) (hb : DA b) :
    (pub "g" ^ₜ a) ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  rw [gxe ha, ex, mkExp_exp hb.2 (mult_ne_one ha hb)]

/-- Two key materials of atoms are equal only with the same exponents. -/
theorem dh2 {a b c d : Bytes} (ha : DA a) (hb : DA b) (hc : DA c) (hd : DA d)
    (h : (pub "g" ^ₜ a) ^ₜ b = (pub "g" ^ₜ c) ^ₜ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [dhe ha hb, dhe hc hd] at h
  have hM := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at hM
  have hf := congrArg (fun r => fw (dhFactors r) a) hM
  simp only [fw2 ha hb, fw2 hc hd] at hf
  have cancel : ∀ {p q : Bytes}, DA p → DA q → mkMult [p] = mkMult [q] → p = q :=
    fun hp hq h' => by rwa [mkMult_atom hp.1, mkMult_atom hq.1] at h'
  by_cases hac : c = a
  · subst hac
    rw [mkMult_comm c b, mkMult_comm c d] at hM
    exact .inl ⟨rfl, cancel hb hd (mkMult_cancel hM)⟩
  · by_cases had : d = a
    · subst had
      rw [mkMult_comm d b] at hM
      exact .inr ⟨rfl, cancel hb hc (mkMult_cancel hM)⟩
    · exfalso; revert hf; by_cases e1 : b = a <;> simp [hac, had, e1]

/-- `(g^b)^a` is corrupt only if `a` or `b` is, for fresh `a`, `b`. -/
theorem dh_corrupt {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace} (ha : isFresh a = true) (hb : isFresh b = true)
    (h : ((gx b ^ₜ a).label tr).IsCorrupt trL) :
    (a.label tr).IsCorrupt trL ∨ (b.label tr).IsCorrupt trL := by
  obtain ⟨x, y, hM⟩ := mult_node_of_atoms (view_fresh hb) (view_fresh ha)
  rw [gx_eq hb, ex, mkExp_exp (ne_one_of_view (view_fresh ha)) (by rw [hM]; exact node_ne_one_of (by decide))] at h
  exact exp_mult_corrupt (dhFactors_of_none (view_fresh ha)) (dhFactors_of_none (view_fresh hb)) h

/-! ## The rules keep the invariant -/

abbrev LP (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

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
  · exact ⟨hid, by simp [allInv, pubInv, hk'.2.1, hp'.2.1], hk'.1, hk'.2.2⟩⟩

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
theorem instr_i4_ok : RuleInvP Instrumentation_Initiator_4 (LP _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h2 := hprems (Prem.linear (LFact.user (Fact.I_Recv σ.id (pub "1") σ.msg))) (by simp [Instrumentation_Initiator_4])
  obtain ⟨hh, hmem⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.St_Initiator_3 σ.id σ.e σ.me σ.re
    σ.psk))) (by simp [Instrumentation_Initiator_4])
  have hsto : stored tr.erase (Fact.St_Initiator_3 σ.id σ.e σ.me σ.re σ.psk) := ⟨hh, hst _ hmem⟩
  simp only [Prem.fact, stateInv_user] at h2
  have h2 : recvOk σ.id σ.msg tr := h2
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Instrumentation_Initiator_4]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Instrumentation_Initiator_4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · obtain ⟨hi, p, -, idR, ck, hl, hR, hI⟩ := h2
      exact ⟨hi, σ.id, p, idR, ck, hl, hsto, hR, hI⟩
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

theorem instr_r4_ok : RuleInvP Instrumentation_Responder_4
    (fun σ _ => (fun _ => secL σ.id σ.psk, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hlen hprems hst
  have h := hprems (Prem.linear (LFact.user (Fact.St_Responder_3 σ.id σ.e σ.re σ.peer σ.psk)))
    (by simp [Instrumentation_Responder_4])
  obtain ⟨hh, hmem⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.St_Responder_3 σ.id σ.e σ.re σ.peer
    σ.psk))) (by simp [Instrumentation_Responder_4])
  have hsto : stored tr.erase (Fact.St_Responder_3 σ.id σ.e σ.re σ.peer σ.psk) := ⟨hh, hst _ hmem⟩
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr := h
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Instrumentation_Responder_4]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Instrumentation_Responder_4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    exact ⟨h0.1, σ.id, h0.2.1, hsto⟩
  · have hm : fr[0].Invariant tr' ∧ fr[0].label tr' = secL σ.id σ.psk :=
      ⟨Bytes.Invariant.mono_fast _ _ _ hle h0.1, labEq_later hle h0.1 h0.2.1⟩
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
  obtain ⟨-, h2b, hashI, ckS, kI, eI, reI, sI, pI', hstoI, hkI'⟩ :=
    (h2 : allInv [σ.ki2r, σ.kr2i] tr ∧ trOk σ.id σ.ki2r σ.kr2i tr ∧ _)
  refine ⟨by simp [eventInv_mkInstance, I_Recv_from_R, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [I_Recv_from_R]⟩⟩
  intro c hc
  simp only [I_Recv_from_R, List.mem_singleton] at hc
  subst hc
  obtain ⟨ckI, pI, -, hkI, hcI, hidI⟩ := h2b
  rcases h1.2.1 σ.n σ.kr2i σ.msg rfl with ⟨ck, hk⟩ | ⟨ck, p, idR, hk, hc, hmi, hml, hash, kk, e, re, rs, p', hsto⟩
  · exact (kdf1_ne_kdf2 (hk.symm.trans hkI)).elim
  · have e1 : ck = ckI := by
      have := (node_inj ((hk2 _).symm.trans (hk.symm.trans (hkI.trans (hk2 _))))).2
      simp only [List.cons.injEq, and_true] at this
      exact this
    have e2 : ck = ckS := by
      have := (node_inj ((hk2 _).symm.trans (hk.symm.trans (hkI'.trans (hk2 _))))).2
      simp only [List.cons.injEq, and_true] at this
      exact this
    subst e1
    subst e2
    obtain rfl := ck2_inj hc hcI
    exact recvOk_later hle ⟨hmi, p, hidI, idR, _, hml, ⟨hash, kk, e, re, rs, p', hsto⟩,
      ⟨hashI, kI, eI, reI, sI, pI', hstoI⟩⟩⟩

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
  have h2 : allInv [σ.ki2r, σ.kr2i] tr ∧ trOk σ.id σ.ki2r σ.kr2i tr ∧ _ := h2
  refine ⟨by simp [eventInv_mkInstance, I_Snd_to_R, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [I_Snd_to_R]⟩⟩
  intro c hc
  simp only [I_Snd_to_R, List.mem_singleton] at hc
  subst hc
  have hn := Bytes.Publishable.mono_fast _ _ _ hle h1.1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle h1.2
  have h2' := allInv_later hle h2.1
  obtain ⟨ck, p, hk1, -, -, -⟩ := h2.2.1
  refine mkMsg (tuple_pub (by simp) ?_) ?_ hsOk_two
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
  have h1 : σ.n.Publishable tr ∧ σ.msg.Invariant tr ∧ ∃ psk, idOk σ.id psk tr ∧ σ.msg.label tr = secL σ.id psk := h1
  obtain ⟨-, h2b, h2c, hash, ckS, kS, eS, reS, rsS, pS, hsto, hkS, hct⟩ :=
    (h2 : allInv [σ.ki2r] tr ∧ below σ.kr2i σ.id tr ∧ trOk σ.id σ.ki2r σ.kr2i tr ∧ _)
  refine ⟨by simp [eventInv_mkInstance, R_Snd_to_I, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [R_Snd_to_I]⟩⟩
  intro c hc
  simp only [R_Snd_to_I, List.mem_singleton] at hc
  subst hc
  obtain ⟨hn, hm, psk, hid, hl⟩ := h1
  have hn' := Bytes.Publishable.mono_fast _ _ _ hle hn
  have hm' := Bytes.Invariant.mono_fast _ _ _ hle hm
  have hl' : σ.msg.label tr' = secL σ.id psk := labEq_later hle hm hl
  have hid' := idOk_later hle hid
  obtain ⟨hk, -, hkc⟩ := below_later hle h2b
  obtain ⟨ck, p, -, hk2', hck, hidp⟩ := trOk_later hle h2c
  have hct' := corruptTo_later hle hct
  have hsto' := stored_later (Trace.erase.mono _ _ hle) hsto
  have e1 : ck = ckS := by
    have := (node_inj ((hk2 _).symm.trans (hk2'.symm.trans (hkS.trans (hk2 _))))).2
    simp only [List.cons.injEq, and_true] at this
    exact this
  subst e1
  have hsec : secL σ.id psk = secL σ.id p := by
    simp only [secL]; rw [← hid'.2, hidp.2]
  refine mkMsg (tuple_pub (by simp) ?_) ?_ hsOk_two
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hn', aead_pub hk hn'.1 (pubInv _ _) hm' (.inl ⟨?_, trivial⟩)⟩
    intro trL hle' hc
    rw [hl']
    have c1 := hkc trL hc
    rw [hid'.2] at c1
    have c2 := hct'.2 trL hc
    obtain ⟨i, hi⟩ := stored_later hle' hsto'
    simp only [secL, Label.isCorrupt_meet]
    exact ⟨c1, i, _, _, _, _, _, _, _, hi, c2⟩
  · intro n k msg he
    obtain ⟨-, rfl, rfl⟩ := tmsg_inj he.symm
    exact .inr ⟨_, p, σ.id, hk2', hck, hm', by rw [hl', hsec], hash, kS, eS, reS, rsS, pS, hsto'⟩⟩

theorem aead_args {k n a m : Bytes} {tr : ProofTrace} (h : aead(k, n, a, m).Publishable tr) :
    k.Invariant tr ∧ n.Invariant tr ∧ a.Invariant tr ∧ m.Invariant tr := by
  have hi := h.1
  rw [haead, node_Invariant] at hi
  exact ⟨hi.1 k (by simp), hi.1 n (by simp), hi.1 a (by simp), hi.1 m (by simp)⟩

theorem allInv_of {xs : List Bytes} {tr : ProofTrace} (h : ∀ x ∈ xs, x.Invariant tr) : allInv xs tr := h

theorem mkHSI0 {id hash ck s psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck, s, psk] tr) (h3 : isFresh s = true) (h4 : s.label tr = ltkL (gx s)) :
    FactInv.inv (Fact.HandshakeState_Initiator_0 id hash ck s psk) tr := ⟨h0, h1, h2, h3, h4⟩
theorem mkHSI1 {id hash ck k e s psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck, k, e, s, psk] tr) (h3 : isFresh s = true) (h4 : ck1 ck psk) (h5 : s.label tr = ltkL (gx s))
    (h6 : isFresh e = true) :
    FactInv.inv (Fact.HandshakeState_Initiator_1 id hash ck k e s psk) tr := ⟨h0, h1, h2, h3, h4, h5, h6⟩
theorem mkHSI2 {id hash ck k e re s psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck, k, e, re, s, psk] tr) (h4 : ck2 ck psk) (h5 : isFresh e = true) (h6 : isFresh s = true)
    (h7 : ckI ck psk e re s) :
    FactInv.inv (Fact.HandshakeState_Initiator_2 id hash ck k e re s psk) tr := ⟨h0, h1, h2, h4, h5, h6, h7⟩
theorem mkHSR0 {id hash ck psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [ck] tr) (h3 : labOk psk (pskL psk) tr) : FactInv.inv (Fact.HandshakeState_Responder_0 id hash ck psk) tr :=
  ⟨h0, h1, h2, h3⟩
theorem mkHSR1 {id hash ck k re rs psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [k, re, rs, psk] tr) (h3 : below ck id tr) (h4 : ck1 ck psk) (h5 : peerOk re rs tr) :
    FactInv.inv (Fact.HandshakeState_Responder_1 id hash ck k re rs psk) tr := ⟨h0, h1, h2, h3, h4, h5⟩
theorem mkHSR2 {id hash ck k e re rs psk : Bytes} {tr : ProofTrace} (h0 : idOk id psk tr) (h1 : hash.Publishable tr)
    (h2 : allInv [k, e, re, rs, psk] tr) (h3 : below ck id tr) (h4 : ck2 ck psk) (h5 : labOk e (ekL (gx e)) tr)
    (h6 : peerOk re rs tr) (h7 : corruptTo kdf2(ck) (dhL (gx e) re rs) tr) (h8 : ckR ck psk e re rs) :
    FactInv.inv (Fact.HandshakeState_Responder_2 id hash ck k e re rs psk) tr := ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
theorem mkSend {m : Bytes} {tr : ProofTrace} (h : msgOk m tr) : FactInv.inv (Fact.Send m) tr := h

theorem init_hs_i_ok : RuleInvF Init_Handshake_Initiator (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Init_Handshake_Initiator σ.id σ.prologue σ.s σ.psk)))
    (by simp [Init_Handshake_Initiator])
  simp only [Prem.fact, stateInv_user] at h
  have h : idOk σ.id σ.psk tr ∧ allInv [σ.prologue, σ.s, σ.psk] tr ∧ isFresh σ.s = true ∧
    σ.s.label tr = ltkL (gx σ.s) := h
  refine ⟨by simp [eventInv_mkInstance, Init_Handshake_Initiator, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Init_Handshake_Initiator]⟩⟩
  intro c hc
  simp only [Init_Handshake_Initiator, List.mem_singleton] at hc
  subst hc
  have h' := allInv_later hle h.2.1
  have hpro := h' σ.prologue (by simp)
  have hs := h' σ.s (by simp)
  have hp := h' σ.psk (by simp)
  exact mkHSI0 (idOk_later hle h.1) (hPub (by inv_tac)) (by simp [allInv, pubInv, hs, hp]) h.2.2.1
    (labEq_later hle (h.2.1 σ.s (by simp)) h.2.2.2)⟩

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
  have h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧ allInv [σ.ck, σ.s, σ.psk] tr ∧ isFresh σ.s = true ∧
    σ.s.label tr = ltkL (gx σ.s) := h1
  have h2 : σ.payload.Publishable tr := h2
  have h3 : labOk σ.e0 (ekL (gx σ.e0)) tr := h3
  refine ⟨by simp [eventInv_mkInstance, Handshake_Initiator_Snd_1, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hsl := labEq_later hle (h1.2.2.1 σ.s (by simp)) h1.2.2.2.2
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
  have hgs := gx_pub h1.2.2.2.1 hs
  have hgsi := hgs.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Handshake_Initiator_Snd_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · trivial
    · refine mkHSI1 hid (hPub ?_) (allInv_of ?_) h1.2.2.2.1 ⟨_, rfl⟩ hsl he.1
      · inv_tac
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> inv_tac
    · refine mkSend (mkMsg (tuple_pub (by simp) ?_) ?_ ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨hge, aead_pubm ?_ (pubInv _ _) ?_ hgs, aead_pubm ?_ (pubInv _ _) ?_ hpay⟩ <;> inv_tac
      · intro n k msg he
        rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl, haead] at he
        have := (node_inj (he.trans (tuple_cons sig_known rfl _ _ _))).2
        simp only [List.cons.injEq, and_true] at this
        (try dsimp only [Handshake_Initiator_Snd_1.c4, Handshake_Initiator_Snd_1.c9, Handshake_Initiator_Snd_1.ck2, Handshake_Initiator_Snd_1.ck7, Handshake_Initiator_Snd_1.hash1, Handshake_Initiator_Snd_1.hash10, Handshake_Initiator_Snd_1.hash5, Handshake_Initiator_Snd_1.hash6, Handshake_Initiator_Snd_1.k3, Handshake_Initiator_Snd_1.k8] at this; rw [tuple_cons sig_known rfl] at this)
        have := (node_inj (this.2.trans (haead _))).1
        simp at this
      · intro X c4' c9' heq
        have := tuple_inj sig_known rfl (by simp) heq
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        refine ⟨σ.e0, rfl, he, fun k n a Y hc => ?_⟩
        (try dsimp only [Handshake_Initiator_Snd_1.c4] at hc)
        rw [haead, haead] at hc
        have := (node_inj hc).2
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨-, -, -, rfl⟩ := this
        exact ⟨σ.s, rfl, h1.2.2.2.1, hs, hsl⟩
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
    isFresh σ.s = true ∧ ck1 σ.ck σ.psk ∧ σ.s.label tr = ltkL (gx σ.s) ∧ isFresh σ.e = true := h1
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
  · refine mkHSI2 hid (hPub ?_) (allInv_of ?_) ⟨σ.ck, _, _, _, h1.2.2.2.2.1, rfl⟩ h1.2.2.2.2.2.2 h1.2.2.2.1
      ⟨σ.ck, h1.2.2.2.2.1, rfl⟩
    · inv_tac
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> inv_tac
  · trivial⟩

theorem itrans_ok : RuleInvP Initiator_to_transport_mode (LP _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s
    σ.psk))) (by simp [Initiator_to_transport_mode])
  obtain ⟨hh1, hmem1⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_2 σ.id σ.hash
    σ.ck σ.k σ.e (gx σ.re) σ.s σ.psk))) (by simp [Initiator_to_transport_mode])
  have hsto : stored tr.erase (Fact.HandshakeState_Initiator_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s σ.psk) :=
    ⟨hh1, hst _ hmem1⟩
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hid, hhash, hall, hck2, -⟩ := (h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧
    allInv [σ.ck, σ.k, σ.e, gx σ.re, σ.s, σ.psk] tr ∧ ck2 σ.ck σ.psk ∧ _)
  refine ⟨by simp [eventInv_mkInstance, Initiator_to_transport_mode, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Initiator_to_transport_mode]⟩⟩
  have hck := allInv_later hle hall σ.ck (by simp)
  intro c hc
  simp only [Initiator_to_transport_mode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨allInv_of (by simp [k1Inv hck, k2Inv hck]), ⟨σ.ck, σ.psk, rfl, rfl, hck2, idOk_later hle hid⟩,
      σ.hash, σ.ck, σ.k, σ.e, gx σ.re, σ.s, σ.psk, stored_later (Trace.erase.mono _ _ hle) hsto, rfl⟩
  · exact Bytes.Publishable.mono_fast _ _ _ hle hhash⟩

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
  · refine mkHSR1 hid (hPub ?_) (allInv_of ?_) ⟨?_, hid.1, ?_⟩ ⟨_, rfl⟩ ?_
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
    · obtain ⟨x, hx, hxl, hc⟩ := (msgOk_later hle (show msgOk _ tr from h2)).2.2 _ _ _ rfl
      obtain ⟨y, hy, hyl⟩ := hc _ _ _ _ rfl
      exact ⟨x, y, hx, hy, hxl, hyl⟩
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
    below σ.ck σ.id tr ∧ ck1 σ.ck σ.psk ∧ peerOk (gx σ.re) (gx σ.rs) tr := h1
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
  · refine mkHSR2 hid (hPub ?_) (allInv_of ?_) ⟨?_, hid.1, ?_⟩ ⟨σ.ck, _, _, _, h1.2.2.2.2.1, rfl⟩ he
      (peerOk_later hle h1.2.2.2.2.2) ⟨?_, ?_⟩ ⟨σ.ck, h1.2.2.2.2.1, rfl⟩
    · inv_tac
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> inv_tac
    · inv_tac
    · intro trL hc
      exact hckc trL (k1_corrupt (k1_corrupt (k1_corrupt hc).1).1).1
    · inv_tac
    · intro trL hc
      obtain ⟨a, b, ha, hb, hla, hlb⟩ := peerOk_later hle h1.2.2.2.2.2
      have c1 := k1_corrupt (k2_corrupt' hc)
      have c2 := k1_corrupt c1.1
      have c3 := c2.2
      have c4 := c1.2
      rw [show pub "g" ^ₜ σ.re = pub "g" ^ₜ a from ha] at c3
      rw [show pub "g" ^ₜ σ.rs = pub "g" ^ₜ b from hb] at c4
      have d1 := dh_corrupt he.1 hla.1 c3
      have d2 := dh_corrupt he.1 hlb.1 c4
      rw [he.2.2, hla.2.2] at d1
      rw [he.2.2, hlb.2.2] at d2
      simp only [dhL, Label.isCorrupt_meet, Label.isCorrupt_join]
      exact ⟨d1, d2.symm⟩
  · refine mkSend (mkMsg (tuple_pub (by simp) ?_) ?_ hsOk_two)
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

theorem rtrans_ok : RuleInvP Responder_to_transport_mode (LP _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re)
    (gx σ.rs) σ.psk))) (by simp [Responder_to_transport_mode])
  obtain ⟨hh1, hmem1⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.HandshakeState_Responder_2 σ.id σ.hash
    σ.ck σ.k σ.e (gx σ.re) (gx σ.rs) σ.psk))) (by simp [Responder_to_transport_mode])
  have hsto : stored tr.erase (Fact.HandshakeState_Responder_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) (gx σ.rs) σ.psk) :=
    ⟨hh1, hst _ hmem1⟩
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hid, hhash, -, hbel, hck2, -, -, hct, -⟩ := (h1 : idOk σ.id σ.psk tr ∧ σ.hash.Publishable tr ∧
    allInv [σ.k, σ.e, gx σ.re, gx σ.rs, σ.psk] tr ∧ below σ.ck σ.id tr ∧ ck2 σ.ck σ.psk ∧ _ ∧ _ ∧ _ ∧ _)
  refine ⟨by simp [eventInv_mkInstance, Responder_to_transport_mode, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Responder_to_transport_mode]⟩⟩
  obtain ⟨hck, hidi, hckc⟩ := below_later hle hbel
  intro c hc
  simp only [Responder_to_transport_mode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨allInv_of (by simp [k1Inv hck]), ⟨k2Inv hck, hidi, fun trL h => hckc trL (k2_corrupt' h)⟩,
      ⟨σ.ck, σ.psk, rfl, rfl, hck2, idOk_later hle hid⟩,
      σ.hash, σ.ck, σ.k, σ.e, gx σ.re, gx σ.rs, σ.psk, stored_later (Trace.erase.mono _ _ hle) hsto, rfl,
      corruptTo_later hle hct⟩
  · exact Bytes.Publishable.mono_fast _ _ _ hle hhash⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_hs_i_ok.toP⟩
  · exact ⟨_, snd1_ok.toP⟩
  · exact ⟨_, recv2_ok.toP⟩
  · exact ⟨_, itrans_ok⟩
  · exact ⟨_, init_hs_r_ok.toP⟩
  · exact ⟨_, recv1_ok.toP⟩
  · exact ⟨_, snd2_ok.toP⟩
  · exact ⟨_, rtrans_ok⟩
  · exact ⟨_, i_recv_ok.toP⟩
  · exact ⟨_, r_recv_ok.toP⟩
  · exact ⟨_, i_snd_ok.toP⟩
  · exact ⟨_, r_snd_ok.toP⟩
  · exact ⟨_, channel_send_ok.toP⟩
  · exact ⟨_, channel_receive_ok.toP⟩
  · exact ⟨_, disclose_sid_ok.toP⟩
  · exact ⟨_, static_keygen_ok.toP⟩
  · exact ⟨_, static_reveal_ok.toP⟩
  · exact ⟨_, ephemeral_keygen_ok.toP⟩
  · exact ⟨_, ephemeral_reveal_ok.toP⟩
  · exact ⟨_, psk_keygen_ok.toP⟩
  · exact ⟨_, psk_reveal_ok.toP⟩
  · exact ⟨_, create_initiator_ok.toP⟩
  · exact ⟨_, instr_i1_ok.toP⟩
  · exact ⟨_, instr_i2_ok.toP⟩
  · exact ⟨_, instr_i3_ok.toP⟩
  · exact ⟨_, instr_i4_ok⟩
  · exact ⟨_, create_responder_ok.toP⟩
  · exact ⟨_, instr_r1_ok.toP⟩
  · exact ⟨_, instr_r2_ok.toP⟩
  · exact ⟨_, instr_r3_ok.toP⟩
  · exact ⟨_, instr_r4_ok⟩

/-! ## Origin lemmas: a session's handshake chain is stored once -/

section Origin
variable {es : List (Entry Fact Action)}
set_option linter.unusedSimpArgs false

/-- Two steps of one rule that consume the same handle at linear position `k` are one step. -/
theorem step_same (hl : LinearE es) {r : Rule Fact Action} {p p' : List (Entry Fact Action)} {σ σ' : r.Vars}
    {hs hs' : List Nat} (h1 : StepAt rules es p r σ hs) (h2 : StepAt rules es p' r σ' hs') {k u : Nat}
    (hk1 : (r.instAt σ hs p.length).linear[k]? = some u) (hk2 : (r.instAt σ' hs' p'.length).linear[k]? = some u) :
    p.length = p'.length := by
  obtain ⟨h, -⟩ := hl _ _ k k u _ _ h1.event h2.event hk1 hk2
  omega

/-- A stored `Init_Handshake_Responder` is a conclusion of `Create_Responder`, of its fresh `id`. -/
theorem inithr_prod (hes : ReachableE rules es) {u : Nat} {id pro psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Init_Handshake_Responder id pro psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Create_Responder.Vars) (hs : List Nat),
      StepAt rules es p Create_Responder σ hs ∧ u = p.length + Create_Responder.nFresh + 1 + 1 ∧ id = freshValue (p.length + 0) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Create_Responder, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Init_Handshake_Responder.injEq] at hf
    obtain ⟨h1, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, by rw [← h1]; exact freshVec_get _ _ 0 (by decide)⟩

/-- A stored `HandshakeState_Responder_0` is a conclusion of `Init_Handshake_Responder`. -/
theorem hsr0_prod (hes : ReachableE rules es) {u : Nat} {id hash ck psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Responder_0 id hash ck psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Init_Handshake_Responder.Vars) (hs : List Nat),
      StepAt rules es p Init_Handshake_Responder σ hs ∧ u = p.length + Init_Handshake_Responder.nFresh + 1 + 0 ∧ id = σ.id := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Init_Handshake_Responder, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.HandshakeState_Responder_0.injEq] at hf
    obtain ⟨h1, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm⟩

/-- A stored `HandshakeState_Responder_1` is a conclusion of `Handshake_Responder_Recv_1`. -/
theorem hsr1_prod (hes : ReachableE rules es) {u : Nat} {id hash ck k re rs psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Responder_1 id hash ck k re rs psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Responder_Recv_1.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Responder_Recv_1 σ hs ∧ u = p.length + Handshake_Responder_Recv_1.nFresh + 1 + 2 ∧ id = σ.id ∧ re = gx σ.re0 ∧ rs = gx σ.rs4 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Responder_Recv_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.HandshakeState_Responder_1.injEq] at hf
    obtain ⟨h1, -, -, -, h5, h6, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h5.symm, h6.symm⟩
  | 3, _ => simp at hf

/-- A stored `HandshakeState_Responder_2` is a conclusion of `Handshake_Responder_Snd_2`. -/
theorem hsr2_prod (hes : ReachableE rules es) {u : Nat} {id hash ck k e re rs psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Responder_2 id hash ck k e re rs psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Responder_Snd_2.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Responder_Snd_2 σ hs ∧ u = p.length + Handshake_Responder_Snd_2.nFresh + 1 + 1 ∧ id = σ.id ∧ e = σ.e0 ∧ re = gx σ.re ∧ rs = gx σ.rs := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Responder_Snd_2, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.HandshakeState_Responder_2.injEq] at hf
    obtain ⟨h1, -, -, -, h5, h6, h7, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h5.symm, h6.symm, h7.symm⟩
  | 2, _ => simp at hf

/-- A stored `MyEk_Responder` is a conclusion of `Handshake_Responder_Snd_2`. -/
theorem myekr_prod (hes : ReachableE rules es) {u : Nat} {id E : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.MyEk_Responder id E)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Responder_Snd_2.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Responder_Snd_2 σ hs ∧ u = p.length + Handshake_Responder_Snd_2.nFresh + 1 + 0 ∧ id = σ.id ∧ E = gx σ.e0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Responder_Snd_2, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.MyEk_Responder.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h2.symm⟩
  | 1, _ => simp at hf
  | 2, _ => simp at hf

/-- A stored `PeerEk_Responder` is a conclusion of `Handshake_Responder_Recv_1`. -/
theorem peerekr_prod (hes : ReachableE rules es) {u : Nat} {id RE : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.PeerEk_Responder id RE)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Responder_Recv_1.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Responder_Recv_1 σ hs ∧ u = p.length + Handshake_Responder_Recv_1.nFresh + 1 + 0 ∧ id = σ.id ∧ RE = gx σ.re0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Responder_Recv_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.PeerEk_Responder.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h2.symm⟩
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ => simp at hf

/-- A stored `PeerLtk_Responder` is a conclusion of `Handshake_Responder_Recv_1`. -/
theorem peerltkr_prod (hes : ReachableE rules es) {u : Nat} {id RS : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.PeerLtk_Responder id RS)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Responder_Recv_1.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Responder_Recv_1 σ hs ∧ u = p.length + Handshake_Responder_Recv_1.nFresh + 1 + 1 ∧ id = σ.id ∧ RS = gx σ.rs4 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Responder_Recv_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.PeerLtk_Responder.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h2.symm⟩
  | 2, _ => simp at hf
  | 3, _ => simp at hf

/-- A stored `St_Responder_3` was stored by `Instrumentation_Responder_3`, which read the `St_Responder_2` and the `MyEk_Responder` of the session. -/
theorem str3_prod (hes : ReachableE rules es) {u : Nat} {id e re peer psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_Responder_3 id e re peer psk)))) :
    (∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_Responder_2 id re peer psk)))) ∧
      ∃ u1 : Nat, es[u1]? = some (.st (.user (Fact.MyEk_Responder id e))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Instrumentation_Responder_3, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [Instrumentation_Responder_3] using this
  match hs, hln with
  | [u0, u1, u2], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Instrumentation_Responder_3]))
    obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Instrumentation_Responder_3]))
    simp only [Instrumentation_Responder_3, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0 hu1
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_Responder_3.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨⟨u0, hu0⟩, u1, hu1⟩

/-- A stored `St_Responder_2` was stored by `Instrumentation_Responder_2`, which read the `PeerEk_Responder` and `PeerLtk_Responder` of the session. -/
theorem str2_prod (hes : ReachableE rules es) {u : Nat} {id re peer psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_Responder_2 id re peer psk)))) :
    (∃ u1 : Nat, es[u1]? = some (.st (.user (Fact.PeerEk_Responder id re)))) ∧
      ∃ u2 : Nat, es[u2]? = some (.st (.user (Fact.PeerLtk_Responder id peer))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Instrumentation_Responder_2, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [Instrumentation_Responder_2] using this
  match hs, hln with
  | [u0, u1, u2], _ =>
    obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Instrumentation_Responder_2]))
    obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [Instrumentation_Responder_2]))
    simp only [Instrumentation_Responder_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu1 hu2
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_Responder_2.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨⟨u1, hu1⟩, u2, hu2⟩
    | 1, _ => simp at hf

/-- A stored `Init_Handshake_Initiator` is a conclusion of `Create_Initiator`, of its fresh `id`. -/
theorem inithi_prod (hes : ReachableE rules es) {u : Nat} {id pro s psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Init_Handshake_Initiator id pro s psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Create_Initiator.Vars) (hs : List Nat),
      StepAt rules es p Create_Initiator σ hs ∧ u = p.length + Create_Initiator.nFresh + 1 + 1 ∧ id = freshValue (p.length + 0) 32 ∧ s = σ.ltk := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Create_Initiator, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Init_Handshake_Initiator.injEq] at hf
    obtain ⟨h1, -, h3, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, by rw [← h1]; exact freshVec_get _ _ 0 (by decide), h3.symm⟩

/-- A stored `St_Initiator_0` is a conclusion of `Create_Initiator`, of its fresh `id`, which read the `Pk` of `me`. -/
theorem sti0_prod (hes : ReachableE rules es) {u : Nat} {id me psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_Initiator_0 id me psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Create_Initiator.Vars) (hs : List Nat),
      StepAt rules es p Create_Initiator σ hs ∧ id = freshValue (p.length + 0) 32 ∧ me = σ.me ∧
      ∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.Pk σ.ltk σ.me))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Create_Initiator, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Create_Initiator] using this
  match hs, hln with
  | [u0, u1], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Create_Initiator]))
    simp only [Create_Initiator, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_Initiator_0.injEq] at hf
      obtain ⟨h1, h2, -⟩ := hf
      exact ⟨pre, σ, _, hstep, by rw [← h1]; exact freshVec_get _ _ 0 (by decide), h2.symm, u0, hu0⟩
    | 1, _ => simp at hf

/-- A stored `Pk` is a conclusion of `static_keygen`: `!Pk(~key, 'g'^~key)`. -/
theorem pk_prod (hes : ReachableE rules es) {u : Nat} {s P : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Pk s P)))) :
    P = gx s := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [static_keygen, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Pk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rfl

/-- A stored `St_Initiator_1` was stored by `Instrumentation_Initiator_1`, which read the session's `St_Initiator_0`. -/
theorem sti1_prod (hes : ReachableE rules es) {u : Nat} {id me psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_Initiator_1 id me psk)))) :
    ∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_Initiator_0 id me psk))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Instrumentation_Initiator_1, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Instrumentation_Initiator_1] using this
  match hs, hln with
  | [u0], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Instrumentation_Initiator_1]))
    simp only [Instrumentation_Initiator_1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_Initiator_1.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      exact ⟨u0, hu0⟩
    | 1, _ => simp at hf

/-- A stored `St_Initiator_2` was stored by `Instrumentation_Initiator_2`, which read the session's `St_Initiator_1` and `MyEk_Initiator`. -/
theorem sti2_prod (hes : ReachableE rules es) {u : Nat} {id e me psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_Initiator_2 id e me psk)))) :
    (∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_Initiator_1 id me psk)))) ∧
      ∃ u1 : Nat, es[u1]? = some (.st (.user (Fact.MyEk_Initiator id e))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Instrumentation_Initiator_2, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [Instrumentation_Initiator_2] using this
  match hs, hln with
  | [u0, u1, u2], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Instrumentation_Initiator_2]))
    obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Instrumentation_Initiator_2]))
    simp only [Instrumentation_Initiator_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0 hu1
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_Initiator_2.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨⟨u0, hu0⟩, u1, hu1⟩

/-- A stored `St_Initiator_3` was stored by `Instrumentation_Initiator_3`, which read the session's `St_Initiator_2` and `PeerEk_Initiator`. -/
theorem sti3_prod (hes : ReachableE rules es) {u : Nat} {id e me re psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_Initiator_3 id e me re psk)))) :
    (∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_Initiator_2 id e me psk)))) ∧
      ∃ u1 : Nat, es[u1]? = some (.st (.user (Fact.PeerEk_Initiator id re))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Instrumentation_Initiator_3, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Instrumentation_Initiator_3] using this
  match hs, hln with
  | [u0, u1], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Instrumentation_Initiator_3]))
    obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Instrumentation_Initiator_3]))
    simp only [Instrumentation_Initiator_3, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0 hu1
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_Initiator_3.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨⟨u0, hu0⟩, u1, hu1⟩
    | 1, _ => simp at hf

/-- A stored `MyEk_Initiator` is a conclusion of `Handshake_Initiator_Snd_1`. -/
theorem myeki_prod (hes : ReachableE rules es) {u : Nat} {id E : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.MyEk_Initiator id E)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Initiator_Snd_1.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Initiator_Snd_1 σ hs ∧ u = p.length + Handshake_Initiator_Snd_1.nFresh + 1 + 0 ∧ id = σ.id ∧ E = gx σ.e0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Initiator_Snd_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.MyEk_Initiator.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h2.symm⟩
  | 1, _ => simp at hf
  | 2, _ => simp at hf

/-- A stored `PeerEk_Initiator` is a conclusion of `Handshake_Initiator_Recv_2`. -/
theorem peereki_prod (hes : ReachableE rules es) {u : Nat} {id RE : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.PeerEk_Initiator id RE)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Initiator_Recv_2.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Initiator_Recv_2 σ hs ∧ u = p.length + Handshake_Initiator_Recv_2.nFresh + 1 + 0 ∧ id = σ.id ∧ RE = gx σ.re0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Initiator_Recv_2, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.PeerEk_Initiator.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h2.symm⟩
  | 1, _ => simp at hf
  | 2, _ => simp at hf

/-- A stored `HandshakeState_Initiator_0` is a conclusion of `Init_Handshake_Initiator`. -/
theorem hsi0_prod (hes : ReachableE rules es) {u : Nat} {id hash ck s psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Initiator_0 id hash ck s psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Init_Handshake_Initiator.Vars) (hs : List Nat),
      StepAt rules es p Init_Handshake_Initiator σ hs ∧ u = p.length + Init_Handshake_Initiator.nFresh + 1 + 0 ∧ id = σ.id ∧ s = σ.s := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Init_Handshake_Initiator, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.HandshakeState_Initiator_0.injEq] at hf
    obtain ⟨h1, -, -, h4, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h4.symm⟩

/-- A stored `HandshakeState_Initiator_1` is a conclusion of `Handshake_Initiator_Snd_1`. -/
theorem hsi1_prod (hes : ReachableE rules es) {u : Nat} {id hash ck k e s psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Initiator_1 id hash ck k e s psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Initiator_Snd_1.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Initiator_Snd_1 σ hs ∧ u = p.length + Handshake_Initiator_Snd_1.nFresh + 1 + 1 ∧ id = σ.id ∧ e = σ.e0 ∧ s = σ.s := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Initiator_Snd_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.HandshakeState_Initiator_1.injEq] at hf
    obtain ⟨h1, -, -, -, h5, h6, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h5.symm, h6.symm⟩
  | 2, _ => simp at hf

/-- A stored `HandshakeState_Initiator_2` is a conclusion of `Handshake_Initiator_Recv_2`. -/
theorem hsi2_prod (hes : ReachableE rules es) {u : Nat} {id hash ck k e re s psk : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Initiator_2 id hash ck k e re s psk)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Handshake_Initiator_Recv_2.Vars) (hs : List Nat),
      StepAt rules es p Handshake_Initiator_Recv_2 σ hs ∧ u = p.length + Handshake_Initiator_Recv_2.nFresh + 1 + 1 ∧ id = σ.id ∧ e = σ.e ∧ re = gx σ.re0 ∧ s = σ.s := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init_Handshake_Initiator, Handshake_Initiator_Snd_1, Handshake_Initiator_Recv_2, Initiator_to_transport_mode, Init_Handshake_Responder, Handshake_Responder_Recv_1, Handshake_Responder_Snd_2, Responder_to_transport_mode, I_Recv_from_R, R_Recv_from_I, I_Snd_to_R, R_Snd_to_I, channel_send, channel_receive, disclose_sid, static_keygen, static_reveal, ephemeral_keygen, ephemeral_reveal, psk_keygen, psk_reveal, Create_Initiator, Instrumentation_Initiator_1, Instrumentation_Initiator_2, Instrumentation_Initiator_3, Instrumentation_Initiator_4, Create_Responder, Instrumentation_Responder_1, Instrumentation_Responder_2, Instrumentation_Responder_3, Instrumentation_Responder_4] at hm; done)
  simp only [Handshake_Initiator_Recv_2, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.HandshakeState_Initiator_2.injEq] at hf
    obtain ⟨h1, -, -, -, h5, h6, h7, -⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, h1.symm, h5.symm, h6.symm, h7.symm⟩
  | 2, _ => simp at hf

/-- A session's `Init_Handshake_Responder` is stored once (its `id` is fresh). -/
theorem inithr_same (hes : ReachableE rules es) {u u' : Nat} {id pro psk pro' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Init_Handshake_Responder id pro psk))))
    (hu' : es[u']? = some (.st (.user (Fact.Init_Handshake_Responder id pro' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid⟩ := inithr_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid'⟩ := inithr_prod hes hu'
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
  omega

/-- A session's `Init_Handshake_Responder` step is unique (it consumes the `Init_Handshake_Responder`). -/
theorem inithsr_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : Init_Handshake_Responder.Vars} {hs hs' : List Nat} (h1 : StepAt rules es p Init_Handshake_Responder σ hs)
    (h2 : StepAt rules es p' Init_Handshake_Responder σ' hs') (hid : σ.id = σ'.id) : p.length = p'.length := by
  have hln : hs.length = 1 := by have := h1.checks.1; simpa [Init_Handshake_Responder] using this
  have hln' : hs'.length = 1 := by have := h2.checks.1; simpa [Init_Handshake_Responder] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0], _, [v0], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [Init_Handshake_Responder]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [Init_Handshake_Responder]))
    simp only [Init_Handshake_Responder, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0 hv0
    rw [← hid] at hv0
    have huv : u0 = v0 := (fun hes _ => inithr_same hes) hes hl hu0 hv0
    subst huv
    exact step_same hl h1 h2 (k := 0) (u := u0) (by simp [Rule.instAt, mkInstance, Init_Handshake_Responder, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, Init_Handshake_Responder, Prem.isLinear])

/-- A session's `HandshakeState_Responder_0` is stored once. -/
theorem hsr0_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {id hash ck psk hash' ck' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Responder_0 id hash ck psk))))
    (hu' : es[u']? = some (.st (.user (Fact.HandshakeState_Responder_0 id hash' ck' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid⟩ := hsr0_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid'⟩ := hsr0_prod hes hu'
  have := inithsr_unique hes hl hst hst' (hid.symm.trans hid')
  omega

/-- A session's `Handshake_Responder_Recv_1` step is unique. -/
theorem recv1_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : Handshake_Responder_Recv_1.Vars} {hs hs' : List Nat} (h1 : StepAt rules es p Handshake_Responder_Recv_1 σ hs)
    (h2 : StepAt rules es p' Handshake_Responder_Recv_1 σ' hs') (hid : σ.id = σ'.id) : p.length = p'.length := by
  have hln : hs.length = 2 := by have := h1.checks.1; simpa [Handshake_Responder_Recv_1] using this
  have hln' : hs'.length = 2 := by have := h2.checks.1; simpa [Handshake_Responder_Recv_1] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1], _, [v0, v1], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Responder_Recv_1]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Responder_Recv_1]))
    simp only [Handshake_Responder_Recv_1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0 hv0
    rw [← hid] at hv0
    have huv : u0 = v0 := (hsr0_same) hes hl hu0 hv0
    subst huv
    exact step_same hl h1 h2 (k := 0) (u := u0) (by simp [Rule.instAt, mkInstance, Handshake_Responder_Recv_1, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, Handshake_Responder_Recv_1, Prem.isLinear])

/-- A session's `HandshakeState_Responder_1` is stored once. -/
theorem hsr1_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {id hash ck k re rs psk hash' ck' k' re' rs' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Responder_1 id hash ck k re rs psk))))
    (hu' : es[u']? = some (.st (.user (Fact.HandshakeState_Responder_1 id hash' ck' k' re' rs' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid, -⟩ := hsr1_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid', -⟩ := hsr1_prod hes hu'
  have := recv1_unique hes hl hst hst' (hid.symm.trans hid')
  omega

/-- A session's `Handshake_Responder_Snd_2` step is unique. -/
theorem snd2_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : Handshake_Responder_Snd_2.Vars} {hs hs' : List Nat} (h1 : StepAt rules es p Handshake_Responder_Snd_2 σ hs)
    (h2 : StepAt rules es p' Handshake_Responder_Snd_2 σ' hs') (hid : σ.id = σ'.id) : p.length = p'.length := by
  have hln : hs.length = 3 := by have := h1.checks.1; simpa [Handshake_Responder_Snd_2] using this
  have hln' : hs'.length = 3 := by have := h2.checks.1; simpa [Handshake_Responder_Snd_2] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2], _, [v0, v1, v2], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Responder_Snd_2]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Responder_Snd_2]))
    simp only [Handshake_Responder_Snd_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0 hv0
    rw [← hid] at hv0
    have huv : u0 = v0 := (hsr1_same) hes hl hu0 hv0
    subst huv
    exact step_same hl h1 h2 (k := 0) (u := u0) (by simp [Rule.instAt, mkInstance, Handshake_Responder_Snd_2, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, Handshake_Responder_Snd_2, Prem.isLinear])

/-- A session's `HandshakeState_Responder_2` is stored once. -/
theorem hsr2_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {id hash ck k e re rs psk hash' ck' k' e' re' rs' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Responder_2 id hash ck k e re rs psk))))
    (hu' : es[u']? = some (.st (.user (Fact.HandshakeState_Responder_2 id hash' ck' k' e' re' rs' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid, -⟩ := hsr2_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid', -⟩ := hsr2_prod hes hu'
  have := snd2_unique hes hl hst hst' (hid.symm.trans hid')
  omega

/-- A session's `Init_Handshake_Initiator` is stored once (its `id` is fresh). -/
theorem inithi_same (hes : ReachableE rules es) {u u' : Nat} {id pro s psk pro' s' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Init_Handshake_Initiator id pro s psk))))
    (hu' : es[u']? = some (.st (.user (Fact.Init_Handshake_Initiator id pro' s' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid, -⟩ := inithi_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid', -⟩ := inithi_prod hes hu'
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
  omega

/-- A session's `Init_Handshake_Initiator` step is unique. -/
theorem inithsi_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : Init_Handshake_Initiator.Vars} {hs hs' : List Nat} (h1 : StepAt rules es p Init_Handshake_Initiator σ hs)
    (h2 : StepAt rules es p' Init_Handshake_Initiator σ' hs') (hid : σ.id = σ'.id) : p.length = p'.length := by
  have hln : hs.length = 1 := by have := h1.checks.1; simpa [Init_Handshake_Initiator] using this
  have hln' : hs'.length = 1 := by have := h2.checks.1; simpa [Init_Handshake_Initiator] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0], _, [v0], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [Init_Handshake_Initiator]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [Init_Handshake_Initiator]))
    simp only [Init_Handshake_Initiator, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0 hv0
    rw [← hid] at hv0
    have huv : u0 = v0 := (fun hes _ => inithi_same hes) hes hl hu0 hv0
    subst huv
    exact step_same hl h1 h2 (k := 0) (u := u0) (by simp [Rule.instAt, mkInstance, Init_Handshake_Initiator, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, Init_Handshake_Initiator, Prem.isLinear])

/-- A session's `HandshakeState_Initiator_0` is stored once. -/
theorem hsi0_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {id hash ck s psk hash' ck' s' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Initiator_0 id hash ck s psk))))
    (hu' : es[u']? = some (.st (.user (Fact.HandshakeState_Initiator_0 id hash' ck' s' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid, -⟩ := hsi0_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid', -⟩ := hsi0_prod hes hu'
  have := inithsi_unique hes hl hst hst' (hid.symm.trans hid')
  omega

/-- A session's `Handshake_Initiator_Snd_1` step is unique. -/
theorem snd1_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : Handshake_Initiator_Snd_1.Vars} {hs hs' : List Nat} (h1 : StepAt rules es p Handshake_Initiator_Snd_1 σ hs)
    (h2 : StepAt rules es p' Handshake_Initiator_Snd_1 σ' hs') (hid : σ.id = σ'.id) : p.length = p'.length := by
  have hln : hs.length = 3 := by have := h1.checks.1; simpa [Handshake_Initiator_Snd_1] using this
  have hln' : hs'.length = 3 := by have := h2.checks.1; simpa [Handshake_Initiator_Snd_1] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2], _, [v0, v1, v2], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Initiator_Snd_1]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Initiator_Snd_1]))
    simp only [Handshake_Initiator_Snd_1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0 hv0
    rw [← hid] at hv0
    have huv : u0 = v0 := (hsi0_same) hes hl hu0 hv0
    subst huv
    exact step_same hl h1 h2 (k := 0) (u := u0) (by simp [Rule.instAt, mkInstance, Handshake_Initiator_Snd_1, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, Handshake_Initiator_Snd_1, Prem.isLinear])

/-- A session's `HandshakeState_Initiator_1` is stored once. -/
theorem hsi1_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {id hash ck k e s psk hash' ck' k' e' s' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Initiator_1 id hash ck k e s psk))))
    (hu' : es[u']? = some (.st (.user (Fact.HandshakeState_Initiator_1 id hash' ck' k' e' s' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid, -⟩ := hsi1_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid', -⟩ := hsi1_prod hes hu'
  have := snd1_unique hes hl hst hst' (hid.symm.trans hid')
  omega

/-- A session's `Handshake_Initiator_Recv_2` step is unique. -/
theorem recv2_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : Handshake_Initiator_Recv_2.Vars} {hs hs' : List Nat} (h1 : StepAt rules es p Handshake_Initiator_Recv_2 σ hs)
    (h2 : StepAt rules es p' Handshake_Initiator_Recv_2 σ' hs') (hid : σ.id = σ'.id) : p.length = p'.length := by
  have hln : hs.length = 2 := by have := h1.checks.1; simpa [Handshake_Initiator_Recv_2] using this
  have hln' : hs'.length = 2 := by have := h2.checks.1; simpa [Handshake_Initiator_Recv_2] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1], _, [v0, v1], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Initiator_Recv_2]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Initiator_Recv_2]))
    simp only [Handshake_Initiator_Recv_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0 hv0
    rw [← hid] at hv0
    have huv : u0 = v0 := (hsi1_same) hes hl hu0 hv0
    subst huv
    exact step_same hl h1 h2 (k := 0) (u := u0) (by simp [Rule.instAt, mkInstance, Handshake_Initiator_Recv_2, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, Handshake_Initiator_Recv_2, Prem.isLinear])

/-- A session's `HandshakeState_Initiator_2` is stored once. -/
theorem hsi2_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {id hash ck k e re s psk hash' ck' k' e' re' s' psk' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.HandshakeState_Initiator_2 id hash ck k e re s psk))))
    (hu' : es[u']? = some (.st (.user (Fact.HandshakeState_Initiator_2 id hash' ck' k' e' re' s' psk')))) : u = u' := by
  obtain ⟨p, σ, hs, hst, rfl, hid, -⟩ := hsi2_prod hes hu
  obtain ⟨p', σ', hs', hst', rfl, hid', -⟩ := hsi2_prod hes hu'
  have := recv2_unique hes hl hst hst' (hid.symm.trans hid')
  omega

/-- Equal positions store equal facts. -/
theorem fact_eq {u u' : Nat} {f f' : Fact} (h : u = u') (hu : es[u]? = some (.st (.user f)))
    (hu' : es[u']? = some (.st (.user f'))) : f = f' := by
  subst h; rw [hu] at hu'; simpa using hu'

theorem es_of_at {i : Nat} {f : Fact} (h : ((build es).at? i : Option (StE Fact)) = some ⟨LFact.user f⟩) :
    es[i]? = some (.st (.user f)) := by
  rw [at?_build_st trace_disjoint] at h
  cases he : es[i]? with
  | none => simp [he] at h
  | some en => cases en <;> simp_all [Entry.st?]

/-- **The responder's claim names its handshake**: the session's stored `St_Responder_3` and
    `HandshakeState_Responder_2` carry the same ephemeral and peer keys (the chain
    `Recv_1 → Snd_2 → Instrumentation_Responder_2, _3` of a session is stored once). -/
theorem resp_chain (hes : ReachableE rules es) (hl : LinearE es) {i j : Nat}
    {id e re peer psk hash ck k eX reX rsX pX : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.St_Responder_3 id e re peer psk))))
    (hj : es[j]? = some (.st (.user (Fact.HandshakeState_Responder_2 id hash ck k eX reX rsX pX)))) :
    gx eX = e ∧ reX = re ∧ rsX = peer := by
  obtain ⟨⟨u0, hu0⟩, u1, hu1⟩ := str3_prod hes hi
  obtain ⟨⟨u2, hu2⟩, u3, hu3⟩ := str2_prod hes hu0
  obtain ⟨pS, σS, hsS, hS, -, hidS, rfl⟩ := myekr_prod hes hu1
  obtain ⟨pA, σA, hsA, hA, -, hidA, rfl⟩ := peerekr_prod hes hu2
  obtain ⟨pB, σB, hsB, hB, -, hidB, rfl⟩ := peerltkr_prod hes hu3
  have hS1 := hS.conc 1 (by simp [Handshake_Responder_Snd_2])
  simp only [Handshake_Responder_Snd_2, List.getElem_cons_succ, List.getElem_cons_zero] at hS1
  rw [← hidS] at hS1
  obtain ⟨-, -, -, -, rfl, rfl, rfl, -⟩ :=
    Fact.HandshakeState_Responder_2.inj (fact_eq (hsr2_same hes hl hj hS1) hj hS1)
  have hln : hsS.length = 3 := by have := hS.checks.1; simpa [Handshake_Responder_Snd_2] using this
  match hsS, hln, hS with
  | [v0, v1, v2], _, hS =>
    obtain ⟨-, hv0⟩ := hS.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Responder_Snd_2]))
    simp only [Handshake_Responder_Snd_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hv0
    have hA2 := hA.conc 2 (by simp [Handshake_Responder_Recv_1])
    have hB2 := hB.conc 2 (by simp [Handshake_Responder_Recv_1])
    simp only [Handshake_Responder_Recv_1, List.getElem_cons_succ, List.getElem_cons_zero] at hA2 hB2
    rw [← hidS] at hv0
    rw [← hidA] at hA2
    rw [← hidB] at hB2
    obtain ⟨-, -, -, -, h5, -, -⟩ := Fact.HandshakeState_Responder_1.inj (fact_eq (hsr1_same hes hl hv0 hA2) hv0 hA2)
    obtain ⟨-, -, -, -, -, h6, -⟩ := Fact.HandshakeState_Responder_1.inj (fact_eq (hsr1_same hes hl hv0 hB2) hv0 hB2)
    exact ⟨rfl, h5, h6⟩

/-- **The initiator's claim names its handshake**: the session's stored `St_Initiator_3` and
    `HandshakeState_Initiator_2` carry the same keys (the chain `Create_Initiator →
    Init_Handshake_Initiator → Snd_1 → Recv_2` of a session is stored once). -/
theorem init_chain (hes : ReachableE rules es) (hl : LinearE es) {i j : Nat}
    {id e me re psk hash ck k eI reI sI pI : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.St_Initiator_3 id e me re psk))))
    (hj : es[j]? = some (.st (.user (Fact.HandshakeState_Initiator_2 id hash ck k eI reI sI pI)))) :
    e = gx eI ∧ me = gx sI ∧ re = reI := by
  obtain ⟨⟨u0, hu0⟩, u1, hu1⟩ := sti3_prod hes hi
  obtain ⟨⟨u2, hu2⟩, u3, hu3⟩ := sti2_prod hes hu0
  obtain ⟨u4, hu4⟩ := sti1_prod hes hu2
  obtain ⟨pC, σC, hsC, hC, hidC, rfl, u5, hu5⟩ := sti0_prod hes hu4
  have hme := pk_prod hes hu5
  obtain ⟨pR, σR, hsR, hR, -, hidR, rfl⟩ := peereki_prod hes hu1
  obtain ⟨pS, σS, hsS, hS, -, hidS, rfl⟩ := myeki_prod hes hu3
  have hR1 := hR.conc 1 (by simp [Handshake_Initiator_Recv_2])
  simp only [Handshake_Initiator_Recv_2, List.getElem_cons_succ, List.getElem_cons_zero] at hR1
  rw [← hidR] at hR1
  obtain ⟨-, -, -, -, rfl, rfl, rfl, -⟩ :=
    Fact.HandshakeState_Initiator_2.inj (fact_eq (hsi2_same hes hl hj hR1) hj hR1)
  have hlnR : hsR.length = 2 := by have := hR.checks.1; simpa [Handshake_Initiator_Recv_2] using this
  match hsR, hlnR, hR with
  | [v0, v1], _, hR =>
    obtain ⟨-, hv0⟩ := hR.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Initiator_Recv_2]))
    simp only [Handshake_Initiator_Recv_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hv0
    rw [← hidR] at hv0
    have hS1 := hS.conc 1 (by simp [Handshake_Initiator_Snd_1])
    simp only [Handshake_Initiator_Snd_1, List.getElem_cons_succ, List.getElem_cons_zero] at hS1
    rw [← hidS] at hS1
    obtain ⟨-, -, -, -, he, hs', -⟩ :=
      Fact.HandshakeState_Initiator_1.inj (fact_eq (hsi1_same hes hl hv0 hS1) hv0 hS1)
    have hlnS : hsS.length = 3 := by have := hS.checks.1; simpa [Handshake_Initiator_Snd_1] using this
    match hsS, hlnS, hS with
    | [w0, w1, w2], _, hS =>
      obtain ⟨-, hw0⟩ := hS.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Initiator_Snd_1]))
      simp only [Handshake_Initiator_Snd_1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hw0
      obtain ⟨pI0, σI0, hsI0, hI0, -, hidI0, hsI0s⟩ := hsi0_prod hes hw0
      have hlnI : hsI0.length = 1 := by have := hI0.checks.1; simpa [Init_Handshake_Initiator] using this
      match hsI0, hlnI, hI0 with
      | [x0], _, hI0 =>
        obtain ⟨-, hx0⟩ := hI0.prem _ (List.getElem_mem (n := 0) (by simp [Init_Handshake_Initiator]))
        simp only [Init_Handshake_Initiator, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hx0
        have hC1 := hC.conc 1 (by simp [Create_Initiator])
        simp only [Create_Initiator, List.getElem_cons_succ, List.getElem_cons_zero] at hC1
        (try dsimp only [Create_Initiator.id] at hC1)
        rw [freshVec_get pC.length 1 0 (by decide), ← hidC] at hC1
        rw [← hidI0, ← hidS] at hx0
        obtain ⟨-, -, hsl, -⟩ := Fact.Init_Handshake_Initiator.inj (fact_eq (inithi_same hes hx0 hC1) hx0 hC1)
        exact ⟨by rw [he], by rw [hme, hs', hsI0s, hsl], rfl⟩

/-- **A shared final chaining key names the peers' keys**: a responder's `ckR` and an initiator's
    `ckI` of one key, with fresh exponents, give `re = g^eR`, `reR = g^eI` and `rsR = g^sI`. -/
theorem ck_match {ck pR eR reR rsR pI eI reI sI : Bytes} (hR : ckR ck pR eR reR rsR) (hI : ckI ck pI eI reI sI)
    (heR : isFresh eR = true) (hpeer : ∃ a b, reR = gx a ∧ rsR = gx b ∧ isFresh a = true ∧ isFresh b = true)
    (heI : isFresh eI = true) (hsI : isFresh sI = true) :
    reI = gx eR ∧ reR = gx eI ∧ rsR = gx sI := by
  obtain ⟨c1, -, rfl⟩ := hR
  obtain ⟨c1', -, h⟩ := hI
  obtain ⟨h1, h2⟩ := k1_inj h
  obtain ⟨h3, h4⟩ := k1_inj h1
  obtain ⟨-, h5⟩ := k1_inj h3
  obtain ⟨a, b, rfl, rfl, ha, hb⟩ := hpeer
  subst h5
  refine ⟨rfl, ?_, ?_⟩
  · rcases dh2 (da_fresh ha) (da_fresh heR) (da_fresh heR) (da_fresh heI) h4 with ⟨h, h'⟩ | ⟨h, -⟩
    · rw [h, h']
    · rw [h]
  · rcases dh2 (da_fresh hb) (da_fresh heR) (da_fresh heR) (da_fresh hsI) h2 with ⟨h, h'⟩ | ⟨h, -⟩
    · rw [h, h']
    · rw [h]

end Origin

/-! ## The lemmas -/

/-- **The responder's secret**: known only once the Diffie-Hellman part of its handshake is
    revealed: `ee` (its ephemeral `e` or the peer's `re`) and `se` (the peer's static key or `e`). -/
theorem resp_secret {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr)
    {msg e re peer psk : Bytes} {claim : Nat}
    (hc : ActionAt tr claim (LAction.user (Action.Secret_INpsk1_4_Responder e re peer psk msg))) :
    (¬∃ attack, ActionAt tr attack (LAction.K msg : LAction Action)) ∨
      (((∃ r, ActionAt tr r (LAction.user (Action.RevealEk e))) ∨
          ∃ r, ActionAt tr r (LAction.user (Action.RevealEk re))) ∧
        ((∃ r, ActionAt tr r (LAction.user (Action.RevealLtk peer))) ∨
          ∃ r, ActionAt tr r (LAction.user (Action.RevealEk e)))) := by
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨-, -, -, hmi, id, hml, hst3⟩ := act_inv hinv hc
  by_cases hK : ∃ attack, ActionAt trP.erase attack (LAction.K msg : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hmj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hmj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
      hml] at hcj
    obtain ⟨-, i2, hash, ck, k, eX, reX, rsX, pX, hi2, hdh⟩ := hcj
    obtain ⟨i3, hi3⟩ := stored_later (prefix_erase_le trP claim) hst3
    rw [hes_eq] at hi2 hi3
    obtain ⟨rfl, rfl, rfl⟩ := resp_chain hes hl (es_of_at hi3) (es_of_at hi2)
    exact hdh
  · exact .inl hK

/-- **The initiator's received secret**: known only once the Diffie-Hellman part of the responder's
    handshake that shares its chaining key is revealed: its `re` or own `e`, and its static key or `re`. -/
theorem init_secret {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr)
    {msg e me re psk : Bytes} {claim : Nat}
    (hc : ActionAt tr claim (LAction.user (Action.Secret_INpsk1_4_Initiator e me re psk msg))) :
    (¬∃ attack, ActionAt tr attack (LAction.K msg : LAction Action)) ∨
      (((∃ r, ActionAt tr r (LAction.user (Action.RevealEk re))) ∨
          ∃ r, ActionAt tr r (LAction.user (Action.RevealEk e))) ∧
        ((∃ r, ActionAt tr r (LAction.user (Action.RevealLtk me))) ∨
          ∃ r, ActionAt tr r (LAction.user (Action.RevealEk re)))) := by
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨-, -, -, hmi, id, p, idR, ck, hml, hst3, ⟨hashR, kR, eR, reR, rsR, pR, hstR⟩,
    ⟨hashI, kI, eI, reI, sI, pI, hstI⟩⟩ := act_inv hinv hc
  by_cases hK : ∃ attack, ActionAt trP.erase attack (LAction.K msg : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hmj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hmj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
      hml] at hcj
    obtain ⟨-, i2, hash, ck', k, eX, reX, rsX, pX, hi2, hdh⟩ := hcj
    have pfx := prefix_erase_le trP claim
    obtain ⟨i3, hi3⟩ := stored_later pfx hst3
    obtain ⟨iR, hiR⟩ := stored_later pfx hstR
    obtain ⟨iI, hiI⟩ := stored_later pfx hstI
    have invR := stored_inv hinv hiR
    have invI := stored_inv hinv hiI
    simp only [stateInv_user] at invR invI
    obtain ⟨-, -, -, -, -, heR, ⟨a, b, hra, hrb, ha, hb⟩, -, hckR⟩ := invR
    obtain ⟨-, -, -, -, heI, hsI, hckI⟩ := invI
    obtain ⟨h1, h2, h3⟩ := ck_match hckR hckI heR.1 ⟨a, b, hra, hrb, ha.1, hb.1⟩ heI hsI
    rw [hes_eq] at hi2 hi3 hiR hiI
    obtain ⟨-, -, -, -, rfl, rfl, rfl, -⟩ := Fact.HandshakeState_Responder_2.inj
      (fact_eq (hsr2_same hes hl (es_of_at hi2) (es_of_at hiR)) (es_of_at hi2) (es_of_at hiR))
    obtain ⟨rfl, rfl, rfl⟩ := init_chain hes hl (es_of_at hi3) (es_of_at hiI)
    rw [h2, h3, ← h1] at hdh
    exact hdh
  · exact .inl hK

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e re peer psk claim hc
  rcases resp_secret h hlin hc with h1 | ⟨-, h1 | h1⟩
  · exact .inl h1
  · exact .inr (.inr h1)
  · exact .inr (.inl h1)

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e re peer psk claim hc
  rcases resp_secret h hlin hc with h1 | ⟨h1, -⟩
  · exact .inl h1
  · exact .inr h1

theorem Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e re peer psk claim hc
  rcases resp_secret h hlin hc with h1 | ⟨h1, -⟩
  · exact .inl h1
  · exact .inr (.inl h1)

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re psk claim hc
  rcases init_secret h hlin hc with h1 | ⟨-, h1⟩
  · exact .inl h1
  · exact .inr h1

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re psk claim hc
  rcases init_secret h hlin hc with h1 | ⟨h1 | h1, -⟩
  · exact .inl h1
  · exact .inr (.inr h1)
  · exact .inr (.inl h1)

theorem Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_INpsk1_4_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re psk claim hc
  rcases init_secret h hlin hc with h1 | ⟨-, h1 | h1⟩
  · exact .inl h1
  · exact .inr (.inl (.inr h1))
  · exact .inr (.inr h1)

end DH

end secrecy_4_passive_INpsk1
