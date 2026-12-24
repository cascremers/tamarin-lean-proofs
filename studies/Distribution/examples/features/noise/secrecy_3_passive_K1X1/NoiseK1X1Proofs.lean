/-
  Design document §16 (D70, D73, D81): the five lemmas of
  `examples/features/noise/secrecy_3_passive_K1X1.spthy` that Tamarin verifies
  (`Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_…_end` with three or four of the reveals of
  `e`, `s`, `re`, `rs`), proven with Bob DyLean's methodology, without hypotheses. D72 renamed the
  theory's `verify` to `verify_u`; its `aead/4` has the label library's role `aead` (D73).

  The responder receives the secret: the initiator's fresh `msg` of `Instrumentation_Initiator_3`,
  sent in the third handshake message `aead(k3, '0', h, msg)`. Its label `secL id` is corrupt once a
  stored `HandshakeState_Initiator_2` of the initiator's session `id` has a corrupt Diffie-Hellman
  part `dhI` (`ee`, `se`, `es` of the initiator's `e`, `s` and the responder's `re`, `rs`): the label
  reads a stored entry (D81), as the handshake's values are not known when `msg` is created. The
  channel records that a ciphertext `aead(k, n, a, p)` is a third message: `k` is the key of a stored
  initiator state, `p` has its label, and `k` is corrupt once that state's `dhI` is (`dh_rev`,
  `k1_rev`). The first message carries an honest ephemeral, the second an honest ephemeral and an
  honest static key (the adversary is passive). The responder's key `k3` is corrupt only once its own
  Diffie-Hellman part `dhR` is (`dh_corrupt`); as the received key is the initiator's, the claim
  records `dhI → dhR`. At lemma level, a session's `HandshakeState_Initiator_2` is stored once
  (Tamarin's injective facts: a fresh `id`, linear handshake states; `same_…` of
  `#tamarin_origin_kit`, D82), so the corrupt state of the label is the claim's.
-/
import Distribution.examples.features.noise.secrecy_3_passive_K1X1.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal
import TamarinDyLean.ProtocolProofs.TraceInvP
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

/- Proof search treats `app`, the normalising constructor, as opaque (D281, design document §11.1
    F1): comparing two message terms never runs the normaliser, so `assumption` and `apply` fail
    or succeed at once where they used to unfold `app` and the Diffie-Hellman normaliser (the
    file's own hypothesis matcher is gone). The kernel, which checks the proofs, is unaffected. -/
attribute [local irreducible] Tamarin.app

namespace secrecy_3_passive_K1X1

namespace Proofs

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- `'g'^x`. -/
abbrev gx (x : Bytes) : Bytes := pub "g" ^ₜ x

def ltkL (P : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.RevealLtk P))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

def ekL (E : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.RevealEk E))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The Diffie-Hellman part of an initiator's third-message key, of its ephemeral `E`, static `S`
    and the responder's ephemeral `RE` and static `RS`: `ee`, `se` (`S`, `RE`) and `es` (`RS`, `E`). -/
def dhI (E S RE RS : Bytes) : Label :=
  ((ekL E).join (ekL RE)).meet (((ltkL S).join (ekL RE)).meet ((ltkL RS).join (ekL E)))

/-- The Diffie-Hellman part of a responder's third-message key, of its ephemeral `E`, static `ME` and
    the initiator's ephemeral `RE` and static `PEER`: `ee`, `es` (`PEER`, `E`) and `se` (`RE`, `ME`). -/
def dhR (E ME RE PEER : Bytes) : Label :=
  ((ekL E).join (ekL RE)).meet (((ltkL PEER).join (ekL E)).meet ((ekL RE).join (ltkL ME)))

/-- The label of the initiator's secret of session `id`: a stored `HandshakeState_Initiator_2` of `id`
    whose Diffie-Hellman part is corrupt (D81). -/
def secL (id : Bytes) : Label where
  IsCorrupt tr := ∃ i hash ck k e re s rs, (tr.at? i : Option (StE Fact)) =
    some ⟨LFact.user (Fact.HandshakeState_Initiator_2 id hash ck k e re s rs)⟩ ∧ (dhI (gx e) (gx s) re rs).IsCorrupt tr
  isCorrupt_mono tr1 tr2 hle := fun ⟨i, hash, ck, k, e, re, s, rs, hi, hc⟩ =>
    ⟨i, hash, ck, k, e, re, s, rs, by
      have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle; rw [hi] at this; exact this,
      (dhI _ _ _ _).isCorrupt_mono _ _ hle hc⟩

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

/-- A value with a fixed label. -/
def labOk (x : Bytes) (L : Label) (tr : ProofTrace) : Prop := isFresh x = true ∧ x.Invariant tr ∧ x.label tr = L

theorem labOk_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : labOk x L tr1) :
    labOk x L tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

/-- An honest static public key `P = g^w`. -/
def pkOk (P : Bytes) (tr : ProofTrace) : Prop := ∃ w, P = gx w ∧ labOk w (ltkL P) tr

/-- An honest ephemeral public key `P = g^w`. -/
def epkOk (P : Bytes) (tr : ProofTrace) : Prop := ∃ w, P = gx w ∧ labOk w (ekL P) tr

theorem pkOk_later {P : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : pkOk P tr1) : pkOk P tr2 :=
  let ⟨w, h1, h2⟩ := h; ⟨w, h1, labOk_later hle h2⟩

theorem epkOk_later {P : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : epkOk P tr1) : epkOk P tr2 :=
  let ⟨w, h1, h2⟩ := h; ⟨w, h1, labOk_later hle h2⟩

theorem labEq_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hi : x.Invariant tr1)
    (h : x.label tr1 = L) : x.label tr2 = L := by
  rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact h

/-- The first component of a pair on the channel that is a power of `'g'` is an honest ephemeral
    (first and second handshake messages; transport messages start with `'0'` or `'1'`). -/
def hs1Ok (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ X Y x, m = ⟪X, Y⟫ → X = gx x → labOk x (ekL X) tr

/-- The second handshake message `<g^e, c4, c6>` encrypts an honest static key in `c4`. -/
def hs2Ok (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ X c5 c7 k n a Y y, m = ⟪X, c5, c7⟫ → c5 = aead(k, n, a, Y) → Y = gx y → labOk y (ltkL Y) tr

/-- A ciphertext on the channel is a third handshake message: under the key of a stored initiator
    state, with a plaintext of that session's label, and the key is corrupt once that state's
    Diffie-Hellman part is. -/
def chanOk (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ k n a p, m = aead(k, n, a, p) → ∃ idI hash ck kk e re s rs,
    Stored tr.erase (Fact.HandshakeState_Initiator_2 idI hash ck kk e re s rs) ∧
    k = kdf2(⟪kdf1(⟪ck, re ^ₜ s⟫), rs ^ₜ e⟫) ∧ p.Invariant tr ∧ p.label tr = secL idI ∧ k.Invariant tr ∧
    ∀ trL, (dhI (gx e) (gx s) re rs).IsCorrupt trL → (k.label tr).IsCorrupt trL

theorem hs1Ok_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : hs1Ok m tr1) : hs1Ok m tr2 :=
  fun X Y x h1 h2 => labOk_later hle (h X Y x h1 h2)

theorem hs2Ok_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : hs2Ok m tr1) : hs2Ok m tr2 :=
  fun X c5 c7 k n a Y y h1 h2 h3 => labOk_later hle (h X c5 c7 k n a Y y h1 h2 h3)

theorem chanOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanOk m tr1) : chanOk m tr2 := by
  intro k n a p hm
  obtain ⟨idI, hash, ck, kk, e, re, s, rs, hst, hk, hpi, hpl, hki, hkc⟩ := h k n a p hm
  refine ⟨idI, hash, ck, kk, e, re, s, rs, Stored.later (Trace.erase.mono _ _ hle) hst, hk,
    Bytes.Invariant.mono_fast _ _ _ hle hpi, labEq_later hle hpi hpl, Bytes.Invariant.mono_fast _ _ _ hle hki, ?_⟩
  rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hki)]
  exact hkc

/-- A channel message. -/
def msgOk (m : Bytes) (tr : ProofTrace) : Prop := m.Publishable tr ∧ chanOk m tr ∧ hs1Ok m tr ∧ hs2Ok m tr

theorem msgOk_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : msgOk m tr1) : msgOk m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, chanOk_later hle h.2.1, hs1Ok_later hle h.2.2.1,
    hs2Ok_later hle h.2.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Init_Handshake_Initiator _ pro s => pro.Invariant tr ∧ labOk s (ltkL (gx s)) tr
    | .HandshakeState_Initiator_0 _ hash ck s => hash.Publishable tr ∧ ck = pub "K1X1" ∧ labOk s (ltkL (gx s)) tr
    | .Handshake_Snd_1 _ p => p.Publishable tr ∧ isPub p = true
    | .Ek e => labOk e (ekL (gx e)) tr
    | .HandshakeState_Initiator_1 _ hash ck e s =>
        hash.Publishable tr ∧ ck = pub "K1X1" ∧ labOk e (ekL (gx e)) tr ∧ labOk s (ltkL (gx s)) tr
    | .Send m => msgOk m tr
    | .Recv m => msgOk m tr
    | .Receivable m => msgOk m tr
    | .HandshakeState_Initiator_2 _ hash ck k e re s rs =>
        hash.Publishable tr ∧ k.Invariant tr ∧ ck = kdf1(⟪pub "K1X1", re ^ₜ e⟫) ∧ labOk e (ekL (gx e)) tr ∧
          labOk s (ltkL (gx s)) tr ∧ epkOk re tr ∧ pkOk rs tr
    | .Handshake_Snd_3 id m => m.Invariant tr ∧ m.label tr = secL id
    | .HandshakeState_Initiator_3 _ hash ck _ _ _ _ _ => hash.Publishable tr ∧ ck.Invariant tr
    | .Transport_Initiator _ k1 k2 => k1.Invariant tr ∧ k2.Invariant tr
    | .SessionId _ h => h.Publishable tr
    | .Init_Handshake_Responder _ pro s P => pro.Invariant tr ∧ labOk s (ltkL (gx s)) tr ∧ pkOk P tr
    | .HandshakeState_Responder_0 _ hash ck s rs =>
        hash.Publishable tr ∧ ck = pub "K1X1" ∧ labOk s (ltkL (gx s)) tr ∧ pkOk rs tr
    | .HandshakeState_Responder_1 _ hash ck re s rs =>
        hash.Publishable tr ∧ ck = pub "K1X1" ∧ labOk s (ltkL (gx s)) tr ∧ pkOk rs tr ∧ epkOk re tr
    | .Handshake_Snd_2 _ p => p.Publishable tr
    | .HandshakeState_Responder_2 _ hash ck k e re s rs =>
        hash.Publishable tr ∧ k.Invariant tr ∧ ck = kdf1(⟪pub "K1X1", re ^ₜ e⟫) ∧ labOk e (ekL (gx e)) tr ∧
          labOk s (ltkL (gx s)) tr ∧ epkOk re tr ∧ pkOk rs tr
    | .HandshakeState_Responder_3 _ hash ck _ _ _ _ _ => hash.Publishable tr ∧ ck.Invariant tr
    | .Transport_Responder _ k1 k2 => k1.Invariant tr ∧ k2.Invariant tr
    | .I_Snd _ n m => (n = pub "0" ∨ n = pub "1") ∧ m.Publishable tr
    | .R_Snd _ n m => (n = pub "0" ∨ n = pub "1") ∧ m.Publishable tr
    | .Pk s P => labOk s (ltkL (gx s)) tr ∧ P = gx s
    | .RevealableEk e => labOk e (ekL (gx e)) tr
    | _ => True
  inv_later f tr1 tr2 hle h := by
    cases f with
    | Init_Handshake_Initiator id pro s => exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, labOk_later hle h.2⟩
    | HandshakeState_Initiator_0 id hash ck s =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, h.2.1, labOk_later hle h.2.2⟩
    | Handshake_Snd_1 id p => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, h.2⟩
    | Ek e => exact labOk_later hle h
    | HandshakeState_Initiator_1 id hash ck e s =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, h.2.1, labOk_later hle h.2.2.1, labOk_later hle h.2.2.2⟩
    | Send m => exact msgOk_later hle h
    | Recv m => exact msgOk_later hle h
    | Receivable m => exact msgOk_later hle h
    | HandshakeState_Initiator_2 id hash ck k e re s rs =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h1, Bytes.Invariant.mono_fast _ _ _ hle h2, h3,
        labOk_later hle h4, labOk_later hle h5, epkOk_later hle h6, pkOk_later hle h7⟩
    | Handshake_Snd_3 id m => exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, labEq_later hle h.1 h.2⟩
    | HandshakeState_Initiator_3 id hash ck k e re s rs =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2⟩
    | Transport_Initiator id k1 k2 =>
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2⟩
    | SessionId id h' => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Init_Handshake_Responder id pro s P =>
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, labOk_later hle h.2.1, pkOk_later hle h.2.2⟩
    | HandshakeState_Responder_0 id hash ck s rs =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, h.2.1, labOk_later hle h.2.2.1, pkOk_later hle h.2.2.2⟩
    | HandshakeState_Responder_1 id hash ck re s rs =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, h.2.1, labOk_later hle h.2.2.1, pkOk_later hle h.2.2.2.1,
        epkOk_later hle h.2.2.2.2⟩
    | Handshake_Snd_2 id p => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | HandshakeState_Responder_2 id hash ck k e re s rs =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h1, Bytes.Invariant.mono_fast _ _ _ hle h2, h3,
        labOk_later hle h4, labOk_later hle h5, epkOk_later hle h6, pkOk_later hle h7⟩
    | HandshakeState_Responder_3 id hash ck k e re s rs =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2⟩
    | Transport_Responder id k1 k2 =>
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2⟩
    | I_Snd id n m => exact ⟨h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | R_Snd id n m => exact ⟨h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | Pk s P => exact ⟨labOk_later hle h.1, h.2⟩
    | RevealableEk e => exact labOk_later hle h
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret_K1X1_3_Responder E ME RE PEER msg => msg.Invariant tr ∧ ∃ idI hash ck k e re s rs,
        msg.label tr = secL idI ∧ Stored tr.erase (Fact.HandshakeState_Initiator_2 idI hash ck k e re s rs) ∧
        ∀ trL, (dhI (gx e) (gx s) re rs).IsCorrupt trL → (dhR E ME RE PEER).IsCorrupt trL
    -- the initiator's claim: its secret has the label of its session, whose state it consumed
    -- (used by `BeyondNoiseK1X1Proofs`)
    | .Secret_K1X1_3_Initiator E S RE RS msg => msg.Invariant tr ∧ ∃ id hash ck k e s,
        msg.label tr = secL id ∧ Stored tr.erase (Fact.HandshakeState_Initiator_2 id hash ck k e RE s RS) ∧
        E = gx e ∧ S = gx s
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

-- origin and uniqueness lemmas, and the stored premises of rule steps (D82)
#tamarin_origin_kit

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
theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

/-- `(g^b)^a` is corrupt only if `a` or `b` is, for fresh `a`, `b` (`exp_exp_corrupt`, D82). -/
theorem dh_corrupt {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace} (ha : isFresh a = true) (hb : isFresh b = true)
    (h : ((gx b ^ₜ a).label tr).IsCorrupt trL) :
    (a.label tr).IsCorrupt trL ∨ (b.label tr).IsCorrupt trL := by
  simp only [gx, ex] at h
  exact exp_exp_corrupt (bytes_disjoint.app_lit _) (.of_view (view_fresh ha)) (.of_view (view_fresh hb)) h

/-- The label of a public name is corrupt. -/
theorem pub_corrupt (s : String) (tr : ProofTrace) (trL : ExecTrace) : ((pub s).label tr).IsCorrupt trL := by
  rw [pub, Literal.literalToBytes.label]; exact Label.isCorrupt_pub _

theorem pair2 (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  rw [tuple_cons sig_known rfl]; rfl

/-- A generic node has the meet of its arguments' labels. -/
theorem label_other {f : String} {args : List Bytes} {tr : ProofTrace} (hf : f ∉ destructors)
    (hns : f ≠ "pk") (hs : shape f args = .other) :
    (node f args).label tr = args.foldr (fun a l => (a.label tr).meet l) Label.pub := by
  rw [node_label]; unfold labelRule; simp only [hf, hns, or_self, ↓reduceIte, hs]

/-- A key derived from a pair whose components are corrupt is corrupt. -/
theorem k1_rev {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace} (ha : (a.label tr).IsCorrupt trL)
    (hb : (b.label tr).IsCorrupt trL) : (kdf1(⟪a, b⟫).label tr).IsCorrupt trL := by
  rw [hk1, label_other (by decide) (by decide) rfl, pair2]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [label_other (by decide) (by decide) rfl]
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet]
  exact ⟨⟨ha, hb, Label.isCorrupt_pub _⟩, Label.isCorrupt_pub _⟩

theorem k2_rev {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace} (ha : (a.label tr).IsCorrupt trL)
    (hb : (b.label tr).IsCorrupt trL) : (kdf2(⟪a, b⟫).label tr).IsCorrupt trL := by
  rw [hk2, label_other (by decide) (by decide) rfl, pair2]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [label_other (by decide) (by decide) rfl]
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet]
  exact ⟨⟨ha, hb, Label.isCorrupt_pub _⟩, Label.isCorrupt_pub _⟩

/-- `(g^b)^a` is corrupt if `a` or `b` is, for fresh `a`, `b` (the converse of `dh_corrupt`;
    `exp_exp_corrupt_of`, D82). -/
theorem dh_rev {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace} (ha : isFresh a = true) (hb : isFresh b = true)
    (h : (a.label tr).IsCorrupt trL ∨ (b.label tr).IsCorrupt trL) : ((gx b ^ₜ a).label tr).IsCorrupt trL := by
  simp only [gx, ex]
  exact exp_exp_corrupt_of (bytes_disjoint.app_lit _) (pub_corrupt "g" tr trL) (.of_view (view_fresh ha))
    (.of_view (view_fresh hb)) h

/-- `g^x = g^y` for a fresh `y`: `x = y` (`mkExp_atom_inj`, D82). -/
theorem gx_inj {x y : Bytes} (hy : isFresh y = true) (h : gx x = gx y) : x = y := by
  simp only [gx, ex] at h
  exact mkExp_atom_inj (bytes_disjoint.app_lit _) (.of_view (view_fresh hy)) h

/-- `g^x` is not a public name other than `'g'`. -/
theorem gx_ne_pub {x : Bytes} {s : String} (hs : s ≠ "g") (h : gx x = pub s) : False := by
  by_cases hx : x = node "one" []
  · subst hx
    rw [gx, ex] at h
    unfold mkExp at h
    rw [if_pos rfl] at h
    exact hs (pub_eq_pub.1 h).symm
  · rw [gx, ex, mkExp_atom (x := pub "g") (bytes_disjoint.app_lit _) hx] at h
    exact pub_ne_node h.symm

/-! ## Messages -/

theorem tup1 (x : Bytes) : ⟪x⟫ = x := by simp [tuple]

theorem t3eq (a b c : Bytes) : ⟪a, b, c⟫ = ⟪a, ⟪b, c⟫⟫ := by rw [pair2 a ⟪b, c⟫, tuple_cons sig_known rfl]

theorem pair_ne_aead {X Y k n a p : Bytes} (h : ⟪X, Y⟫ = aead(k, n, a, p)) : False := by
  rw [pair2, haead] at h
  have := (node_inj h).1
  simp at this

theorem isPub_ne_pair {p X Y : Bytes} (hp : isPub p = true) (h : p = ⟪X, Y⟫) : False := by
  have := view_none_of_pub bytes_disjoint hp
  rw [h, pair2, node_view] at this
  cases this

theorem chanOk_pair {X Y : Bytes} {tr : ProofTrace} : chanOk ⟪X, Y⟫ tr := fun _ _ _ _ h => (pair_ne_aead h).elim

theorem chanOk_triple {X Y Z : Bytes} {tr : ProofTrace} : chanOk ⟪X, Y, Z⟫ tr := by rw [t3eq]; exact chanOk_pair

theorem hs1Ok_aead {k n a p : Bytes} {tr : ProofTrace} : hs1Ok aead(k, n, a, p) tr :=
  fun _ _ _ h _ => (pair_ne_aead h.symm).elim

theorem hs2Ok_aead {k n a p : Bytes} {tr : ProofTrace} : hs2Ok aead(k, n, a, p) tr := by
  intro X c5 c7 k' n' a' Y y h _ _
  rw [t3eq] at h
  exact (pair_ne_aead h.symm).elim

/-- A transport message `<n, aead(k, n, '0', msg)>` of a public `msg` and a nonce `'0'` or `'1'`. -/
theorem tmsg_ok {n k msg : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (hn : n = pub "0" ∨ n = pub "1")
    (hm : msg.Publishable tr) (hk : k.Invariant tr) : msgOk ⟪n, aead(k, n, pub "0", msg)⟫ tr' := by
  have hn' : n.Publishable tr' := by rcases hn with rfl | rfl <;> exact pub_publishable _ _
  have hm' := Bytes.Publishable.mono_fast _ _ _ hle hm
  have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
  refine ⟨tuple_pub (by simp) ?_, chanOk_pair, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hn', aead_pubm hk' hn'.1 (pubInv _ _) hm'⟩
  · intro X Y x he hx
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    rw [← this.1] at hx
    rcases hn with rfl | rfl
    · exact (gx_ne_pub (by decide) hx.symm).elim
    · exact (gx_ne_pub (by decide) hx.symm).elim
  · intro X c5 c7 k' n' a Y y he
    rw [t3eq] at he
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    exact (pair_ne_aead this.2.symm).elim

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)

abbrev LP (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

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

theorem create_initiator_ok : RuleInvF Create_Initiator (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Pk σ.ltk σ.me))) (by simp [Create_Initiator])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : labOk σ.ltk (ltkL (gx σ.ltk)) tr ∧ σ.me = gx σ.ltk := hk
  refine ⟨by simp [eventInv_mkInstance, Create_Initiator, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Create_Initiator]⟩⟩
  intro c hc
  simp only [Create_Initiator, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨pubInv _ _, labOk_later hle hk.1⟩⟩

theorem create_responder_ok : RuleInvF Create_Responder (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Pk σ.ltk σ.me))) (by simp [Create_Responder])
  have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.whatever σ.peer))) (by simp [Create_Responder])
  simp only [Prem.fact, stateInv_user] at hk hp
  have hk : labOk σ.ltk (ltkL (gx σ.ltk)) tr ∧ σ.me = gx σ.ltk := hk
  have hp : labOk σ.whatever (ltkL (gx σ.whatever)) tr ∧ σ.peer = gx σ.whatever := hp
  refine ⟨by simp [eventInv_mkInstance, Create_Responder, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Create_Responder]⟩⟩
  intro c hc
  simp only [Create_Responder, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · refine ⟨pubInv _ _, labOk_later hle hk.1, σ.whatever, hp.2, ?_⟩
    rw [hp.2]; exact labOk_later hle hp.1⟩


theorem instr_i1_ok : RuleInvF Instrumentation_Initiator_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Initiator_1, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Initiator_1]⟩⟩
  intro c hc
  simp only [Instrumentation_Initiator_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨isPub_publishable hwf.2.2 tr', hwf.2.2⟩⟩

theorem instr_i2_ok : RuleInvF Instrumentation_Initiator_2 (L0 _) := RuleInv.toF ⟨by rule_triv Instrumentation_Initiator_2⟩

theorem instr_i3_ok : RuleInvF Instrumentation_Initiator_3 (fun σ _ => (fun _ => secL σ.id, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Initiator_3, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Initiator_3]⟩⟩
  have h0 := hfr 0 (by decide)
  intro c hc
  simp only [Instrumentation_Initiator_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h0.1, labEq_later hle h0.1 h0.2.1⟩⟩

theorem instr_i4_ok : RuleInvF Instrumentation_Initiator_4 (L0 _) := RuleInv.toF ⟨by rule_triv Instrumentation_Initiator_4⟩

theorem instr_i5_ok : RuleInvF Instrumentation_Initiator_5 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Initiator_5, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Initiator_5]⟩⟩
  intro c hc
  simp only [Instrumentation_Initiator_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨.inr rfl, isPub_publishable hwf.2.2.2.2.2 tr'⟩⟩

theorem instr_r1_ok : RuleInvF Instrumentation_Responder_1 (L0 _) := RuleInv.toF ⟨by rule_triv Instrumentation_Responder_1⟩

theorem instr_r2_ok : RuleInvF Instrumentation_Responder_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Responder_2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Responder_2]⟩⟩
  intro c hc
  simp only [Instrumentation_Responder_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact isPub_publishable hwf.2.2.2.2 tr'⟩

theorem instr_r3_ok : RuleInvF Instrumentation_Responder_3 (L0 _) := RuleInv.toF ⟨by rule_triv Instrumentation_Responder_3⟩

theorem instr_r4_ok : RuleInvF Instrumentation_Responder_4 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Instrumentation_Responder_4, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Instrumentation_Responder_4]⟩⟩
  intro c hc
  simp only [Instrumentation_Responder_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨.inl rfl, isPub_publishable hwf.2.2.2.2.2 tr'⟩⟩

theorem instr_r5_ok : RuleInvF Instrumentation_Responder_5 (L0 _) := RuleInv.toF ⟨by rule_triv Instrumentation_Responder_5⟩

theorem i_recv_ok : RuleInvF I_Recv_from_R (L0 _) := RuleInv.toF ⟨by rule_triv I_Recv_from_R⟩

theorem r_recv_ok : RuleInvF R_Recv_from_I (L0 _) := RuleInv.toF ⟨by rule_triv R_Recv_from_I⟩

theorem i_snd_ok : RuleInvF I_Snd_to_R (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.I_Snd σ.id σ.n σ.msg))) (by simp [I_Snd_to_R])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Transport_Initiator σ.id σ.ki2r σ.kr2i))) (by simp [I_Snd_to_R])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : (σ.n = pub "0" ∨ σ.n = pub "1") ∧ σ.msg.Publishable tr := h1
  have h2 : σ.ki2r.Invariant tr ∧ σ.kr2i.Invariant tr := h2
  refine ⟨by simp [eventInv_mkInstance, I_Snd_to_R, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [I_Snd_to_R]⟩⟩
  intro c hc
  simp only [I_Snd_to_R, List.mem_singleton] at hc
  subst hc
  exact tmsg_ok hle h1.1 h1.2 h2.1⟩

theorem r_snd_ok : RuleInvF R_Snd_to_I (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.R_Snd σ.id σ.n σ.msg))) (by simp [R_Snd_to_I])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Transport_Responder σ.id σ.ki2r σ.kr2i))) (by simp [R_Snd_to_I])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : (σ.n = pub "0" ∨ σ.n = pub "1") ∧ σ.msg.Publishable tr := h1
  have h2 : σ.ki2r.Invariant tr ∧ σ.kr2i.Invariant tr := h2
  refine ⟨by simp [eventInv_mkInstance, R_Snd_to_I, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [R_Snd_to_I]⟩⟩
  intro c hc
  simp only [R_Snd_to_I, List.mem_singleton] at hc
  subst hc
  exact tmsg_ok hle h1.1 h1.2 h2.2⟩

theorem init_hs_i_ok : RuleInvF Init_Handshake_Initiator (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Init_Handshake_Initiator σ.id σ.prologue σ.s)))
    (by simp [Init_Handshake_Initiator])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.prologue.Invariant tr ∧ labOk σ.s (ltkL (gx σ.s)) tr := h
  refine ⟨by simp [eventInv_mkInstance, Init_Handshake_Initiator, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Init_Handshake_Initiator]⟩⟩
  intro c hc
  simp only [Init_Handshake_Initiator, List.mem_singleton] at hc
  subst hc
  have hpro := Bytes.Invariant.mono_fast _ _ _ hle h.1
  have hs := labOk_later hle h.2
  have hgs := (gx_pub hs.1 hs.2.1).1
  exact ⟨hPub (by inv_tac), rfl, hs⟩⟩

set_option maxHeartbeats 1000000 in
theorem snd1_ok : RuleInvF Handshake_Initiator_Snd_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_0 σ.id σ.hash σ.ck σ.s)))
    (by simp [Handshake_Initiator_Snd_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Handshake_Snd_1 σ.id σ.payload))) (by simp [Handshake_Initiator_Snd_1])
  have h3 := hprems (Prem.linear (LFact.user (Fact.Ek σ.e0))) (by simp [Handshake_Initiator_Snd_1])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  have h1 : σ.hash.Publishable tr ∧ σ.ck = pub "K1X1" ∧ labOk σ.s (ltkL (gx σ.s)) tr := h1
  have h2 : σ.payload.Publishable tr ∧ isPub σ.payload = true := h2
  have h3 : labOk σ.e0 (ekL (gx σ.e0)) tr := h3
  refine ⟨by simp [eventInv_mkInstance, Handshake_Initiator_Snd_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.1).1
    have hpay := Bytes.Publishable.mono_fast _ _ _ hle h2.1
    have hpayi := hpay.1
    have he := labOk_later hle h3
    have hge := gx_pub he.1 he.2.1
    have hgei := hge.1
    intro c hc
    simp only [Handshake_Initiator_Snd_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · trivial
    · exact ⟨hPub (by inv_tac), h1.2.1, he, labOk_later hle h1.2.2⟩
    · refine ⟨tuple_pub (by simp) ?_, chanOk_pair, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hge, hpay⟩
      · intro X Y x heq hx
        have := tuple_inj sig_known rfl (by simp) heq
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, -⟩ := this
        obtain rfl := gx_inj he.1 hx.symm
        exact he
      · intro X c5 c7 k n a Y y heq
        rw [t3eq] at heq
        have := tuple_inj sig_known rfl (by simp) heq
        simp only [List.cons.injEq, and_true] at this
        exact (isPub_ne_pair h2.2 this.2).elim
  · simp [Handshake_Initiator_Snd_1]⟩

set_option maxHeartbeats 2000000 in
theorem recv2_ok : RuleInvF Handshake_Initiator_Recv_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_1 σ.id σ.hash σ.ck σ.e σ.s)))
    (by simp [Handshake_Initiator_Recv_2])
  have h2 := hprems _ (List.getElem_mem (l := Handshake_Initiator_Recv_2.prems σ fr) (n := 1)
    (by simp [Handshake_Initiator_Recv_2]))
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Handshake_Initiator_Recv_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact,
    stateInv_user] at h2
  have h1 : σ.hash.Publishable tr ∧ σ.ck = pub "K1X1" ∧ labOk σ.e (ekL (gx σ.e)) tr ∧
    labOk σ.s (ltkL (gx σ.s)) tr := h1
  have h2 : msgOk _ tr := h2
  refine ⟨by simp [eventInv_mkInstance, Handshake_Initiator_Recv_2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Handshake_Initiator_Recv_2]⟩⟩
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.1).1
  have he := labOk_later hle h1.2.2.1
  have hei := he.2.1
  have hs' := labOk_later hle h1.2.2.2
  have hck : σ.ck.Invariant tr' := by rw [h1.2.1]; exact pubInv _ _
  have h2' := msgOk_later hle h2
  have hm := tuple_args_publishable sig_known rfl h2'.1 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨hre, hc5, hc7⟩ := hm
  have hrei := hre.1
  have hc5i := hc5.1
  have hc7i := hc7.1
  intro c hc
  simp only [Handshake_Initiator_Recv_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · refine ⟨hPub (by inv_tac), by inv_tac, by (try dsimp only [Handshake_Initiator_Recv_2.ck2]); rw [h1.2.1],
      he, hs', ⟨σ.re0, rfl, ?_⟩, ⟨σ.rs4, rfl, ?_⟩⟩
    · exact h2'.2.2.1 _ _ σ.re0 (t3eq _ _ _) rfl
    · exact h2'.2.2.2 _ _ _ _ _ _ _ σ.rs4 rfl rfl rfl
  · trivial⟩

set_option maxHeartbeats 2000000 in
theorem snd3_ok : RuleInvP Handshake_Initiator_Snd_3 (LP _) := ⟨by
  intro σ hs fr tr hwf _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s
    (gx σ.rs)))) (by simp [Handshake_Initiator_Snd_3])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Handshake_Snd_3 σ.id σ.payload))) (by simp [Handshake_Initiator_Snd_3])
  have hsto : Stored tr.erase (Fact.HandshakeState_Initiator_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s (gx σ.rs)) :=
    Handshake_Initiator_Snd_3.storedPrem_0 hlen hst
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hhash0, hk0, hck, he0, hs0, ⟨a, hra, ha0⟩, ⟨b, hrb, hb0⟩⟩ := (h1 : σ.hash.Publishable tr ∧ σ.k.Invariant tr ∧
    σ.ck = kdf1(⟪pub "K1X1", gx σ.re ^ₜ σ.e⟫) ∧ labOk σ.e (ekL (gx σ.e)) tr ∧ labOk σ.s (ltkL (gx σ.s)) tr ∧
    epkOk (gx σ.re) tr ∧ pkOk (gx σ.rs) tr)
  have h2 : σ.payload.Invariant tr ∧ σ.payload.label tr = secL σ.id := h2
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Handshake_Initiator_Snd_3]⟩⟩
  · rw [eventInv_mkInstance]
    intro a' ha'
    simp only [Handshake_Initiator_Snd_3, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact ⟨h2.1, σ.id, σ.hash, σ.ck, σ.k, σ.e, σ.s, h2.2, hsto, rfl, rfl⟩
    · trivial
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle hhash0).1
  have he := labOk_later hle he0
  have hs' := labOk_later hle hs0
  have ha := labOk_later hle ha0
  have hb := labOk_later hle hb0
  have hei := he.2.1
  have hsi := hs'.2.1
  have hra' : pub "g" ^ₜ σ.re = pub "g" ^ₜ a := hra
  have hrb' : pub "g" ^ₜ σ.rs = pub "g" ^ₜ b := hrb
  have hre : (pub "g" ^ₜ σ.re).Invariant tr' := by rw [hra']; exact eInv (pubInv _ _) ha.2.1
  have hrs : (pub "g" ^ₜ σ.rs).Invariant tr' := by rw [hrb']; exact eInv (pubInv _ _) hb.2.1
  have hcki : σ.ck.Invariant tr' := by rw [hck]; inv_tac
  have hpay := Bytes.Invariant.mono_fast _ _ _ hle h2.1
  have hpl : σ.payload.label tr' = secL σ.id := labEq_later hle h2.1 h2.2
  have hsto' := Stored.later (Trace.erase.mono _ _ hle) hsto
  have hk3i : (kdf2(⟪kdf1(⟪σ.ck, gx σ.re ^ₜ σ.s⟫), gx σ.rs ^ₜ σ.e⟫)).Invariant tr' := by inv_tac
  have fwd : ∀ trL, ((kdf2(⟪kdf1(⟪σ.ck, gx σ.re ^ₜ σ.s⟫), gx σ.rs ^ₜ σ.e⟫)).label tr').IsCorrupt trL →
      (dhI (gx σ.e) (gx σ.s) (gx σ.re) (gx σ.rs)).IsCorrupt trL := by
    intro trL hc
    have c1 := k2_corrupt hc
    have c2 := k1_corrupt c1.1
    rw [hck] at c2
    have c3 := k1_corrupt c2.1
    have ee := c3.2
    have se := c2.2
    have es := c1.2
    try simp only [gx] at ee se es
    rw [hra'] at ee se
    rw [hrb'] at es
    have d1 := dh_corrupt he.1 ha.1 ee
    have d2 := dh_corrupt hs'.1 ha.1 se
    have d3 := dh_corrupt he.1 hb.1 es
    rw [he.2.2, ha.2.2] at d1
    rw [hs'.2.2, ha.2.2] at d2
    rw [he.2.2, hb.2.2] at d3
    simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join]
    exact ⟨d1, d2, d3.symm⟩
  have rev : ∀ trL, (dhI (gx σ.e) (gx σ.s) (gx σ.re) (gx σ.rs)).IsCorrupt trL →
      ((kdf2(⟪kdf1(⟪σ.ck, gx σ.re ^ₜ σ.s⟫), gx σ.rs ^ₜ σ.e⟫)).label tr').IsCorrupt trL := by
    intro trL hc
    simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at hc
    obtain ⟨d1, d2, d3⟩ := hc
    rw [← he.2.2, ← ha.2.2] at d1
    rw [← hs'.2.2, ← ha.2.2] at d2
    rw [← he.2.2, ← hb.2.2] at d3
    refine k2_rev (k1_rev ?_ ?_) ?_
    · rw [hck]; refine k1_rev (pub_corrupt _ _ _) ?_
      try simp only [gx]
      rw [hra']; exact dh_rev he.1 ha.1 d1
    · try simp only [gx]
      rw [hra']; exact dh_rev hs'.1 ha.1 d2
    · try simp only [gx]
      rw [hrb']; exact dh_rev he.1 hb.1 d3.symm
  have hc4 : (Handshake_Initiator_Snd_3.c4 σ fr).Publishable tr' := by
    refine aead_pub hk3i (pubInv _ _) hhash hpay (.inl ⟨?_, trivial⟩)
    intro trL hle' hc
    rw [hpl]
    obtain ⟨i, hi⟩ := Stored.later hle' hsto'
    exact ⟨i, _, _, _, _, _, _, _, hi, fwd trL hc⟩
  have hc4i := hc4.1
  intro c hc
  simp only [Handshake_Initiator_Snd_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨hPub (by inv_tac), by inv_tac⟩
  · show msgOk ⟪Handshake_Initiator_Snd_3.c4 σ fr⟫ tr'
    rw [tup1]
    refine ⟨hc4, ?_, hs1Ok_aead, hs2Ok_aead⟩
    intro k n a' p heq
    have h4 := (node_inj ((haead _).symm.trans (heq.trans (haead _)))).2
    simp only [List.cons.injEq, and_true] at h4
    obtain ⟨rfl, -, -, rfl⟩ := h4
    exact ⟨σ.id, σ.hash, σ.ck, σ.k, σ.e, gx σ.re, σ.s, gx σ.rs, hsto', rfl, hpay, hpl, hk3i, rev⟩⟩

theorem itrans_ok : RuleInvF Initiator_to_transport_mode (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Initiator_3 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s
    (gx σ.rs)))) (by simp [Initiator_to_transport_mode])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.hash.Publishable tr ∧ σ.ck.Invariant tr := h1
  refine ⟨by simp [eventInv_mkInstance, Initiator_to_transport_mode, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Initiator_to_transport_mode]⟩⟩
  have hck := Bytes.Invariant.mono_fast _ _ _ hle h1.2
  intro c hc
  simp only [Initiator_to_transport_mode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨k1Inv hck, k2Inv hck⟩
  · exact Bytes.Publishable.mono_fast _ _ _ hle h1.1⟩

theorem init_hs_r_ok : RuleInvF Init_Handshake_Responder (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Init_Handshake_Responder σ.id σ.prologue σ.s (gx σ.rs))))
    (by simp [Init_Handshake_Responder])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hpro0, hs0, w, hw, hw0⟩ := (h : σ.prologue.Invariant tr ∧ labOk σ.s (ltkL (gx σ.s)) tr ∧ pkOk (gx σ.rs) tr)
  refine ⟨by simp [eventInv_mkInstance, Init_Handshake_Responder, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Init_Handshake_Responder]⟩⟩
  intro c hc
  simp only [Init_Handshake_Responder, List.mem_singleton] at hc
  subst hc
  have hpro := Bytes.Invariant.mono_fast _ _ _ hle hpro0
  have hwl := labOk_later hle hw0
  have hrs : (pub "g" ^ₜ σ.rs).Invariant tr' := by
    rw [show pub "g" ^ₜ σ.rs = pub "g" ^ₜ w from hw]; exact eInv (pubInv _ _) hwl.2.1
  exact ⟨hPub (by inv_tac), rfl, labOk_later hle hs0, w, hw, hwl⟩⟩

set_option maxHeartbeats 2000000 in
theorem recv1_ok : RuleInvF Handshake_Responder_Recv_1 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_0 σ.id σ.hash σ.ck σ.s (gx σ.rs))))
    (by simp [Handshake_Responder_Recv_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Recv ⟪gx σ.re0, σ.payload⟫))) (by simp [Handshake_Responder_Recv_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.hash.Publishable tr ∧ σ.ck = pub "K1X1" ∧ labOk σ.s (ltkL (gx σ.s)) tr ∧ pkOk (gx σ.rs) tr := h1
  have h2 : msgOk ⟪gx σ.re0, σ.payload⟫ tr := h2
  refine ⟨by simp [eventInv_mkInstance, Handshake_Responder_Recv_1, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Handshake_Responder_Recv_1]⟩⟩
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle h1.1).1
  have h2' := msgOk_later hle h2
  have hm := tuple_args_publishable sig_known rfl h2'.1 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨hre, hpay⟩ := hm
  have hrei := hre.1
  have hpayi := hpay.1
  intro c hc
  simp only [Handshake_Responder_Recv_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · trivial
  · exact ⟨hPub (by inv_tac), h1.2.1, labOk_later hle h1.2.2.1, pkOk_later hle h1.2.2.2,
      σ.re0, rfl, h2'.2.2.1 _ _ σ.re0 rfl rfl⟩
  · trivial⟩

set_option maxHeartbeats 2000000 in
theorem snd2_ok : RuleInvF Handshake_Responder_Snd_2 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_1 σ.id σ.hash σ.ck (gx σ.re) σ.s
    (gx σ.rs)))) (by simp [Handshake_Responder_Snd_2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Handshake_Snd_2 σ.id σ.payload))) (by simp [Handshake_Responder_Snd_2])
  have h3 := hprems (Prem.linear (LFact.user (Fact.Ek σ.e0))) (by simp [Handshake_Responder_Snd_2])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  obtain ⟨hhash0, hck, hs0, hrs0, ⟨a, hra, ha0⟩⟩ := (h1 : σ.hash.Publishable tr ∧ σ.ck = pub "K1X1" ∧
    labOk σ.s (ltkL (gx σ.s)) tr ∧ pkOk (gx σ.rs) tr ∧ epkOk (gx σ.re) tr)
  have h2 : σ.payload.Publishable tr := h2
  have h3 : labOk σ.e0 (ekL (gx σ.e0)) tr := h3
  refine ⟨by simp [eventInv_mkInstance, Handshake_Responder_Snd_2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Handshake_Responder_Snd_2]⟩⟩
  have hhash := (Bytes.Publishable.mono_fast _ _ _ hle hhash0).1
  have hs' := labOk_later hle hs0
  have hsi := hs'.2.1
  have ha := labOk_later hle ha0
  have hre : (pub "g" ^ₜ σ.re).Invariant tr' := by
    rw [show pub "g" ^ₜ σ.re = pub "g" ^ₜ a from hra]; exact eInv (pubInv _ _) ha.2.1
  have hcki : σ.ck.Invariant tr' := by rw [hck]; exact pubInv _ _
  have hpay := Bytes.Publishable.mono_fast _ _ _ hle h2
  have hpayi := hpay.1
  have he := labOk_later hle h3
  have hei := he.2.1
  have hge := gx_pub he.1 he.2.1
  have hgei := hge.1
  have hgs := gx_pub hs'.1 hsi
  have hgsi := hgs.1
  intro c hc
  simp only [Handshake_Responder_Snd_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · trivial
  · exact ⟨hPub (by inv_tac), by inv_tac, by (try dsimp only [Handshake_Responder_Snd_2.ck2]); rw [hck], he, hs',
      ⟨a, hra, ha⟩, pkOk_later hle hrs0⟩
  · refine ⟨tuple_pub (by simp) ?_, chanOk_triple, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨hge, aead_pubm ?_ (pubInv _ _) ?_ hgs, aead_pubm ?_ (pubInv _ _) ?_ hpay⟩ <;> inv_tac
    · intro X Y x heq hx
      rw [t3eq] at heq
      have := tuple_inj sig_known rfl (by simp) heq
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, -⟩ := this
      obtain rfl := gx_inj he.1 hx.symm
      exact he
    · intro X c5 c7 k n a' Y y heq hc5 hY
      have := tuple_inj sig_known rfl (by simp) heq
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, h4, -⟩ := this
      have h5 := h4.trans hc5
      have h6 := (node_inj ((haead _).symm.trans (h5.trans (haead _)))).2
      simp only [List.cons.injEq, and_true] at h6
      subst hY
      obtain rfl := gx_inj hs'.1 h6.2.2.2.symm
      exact hs'⟩

set_option maxHeartbeats 2000000 in
theorem recv3_ok : RuleInvF Handshake_Responder_Recv_3 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_2 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s
    (gx σ.rs)))) (by simp [Handshake_Responder_Recv_3])
  have h2 := hprems _ (List.getElem_mem (l := Handshake_Responder_Recv_3.prems σ fr) (n := 1)
    (by simp [Handshake_Responder_Recv_3]))
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Handshake_Responder_Recv_3, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact,
    stateInv_user] at h2
  obtain ⟨hhash0, hk0, hck, he0, hs0, ⟨a, hra, ha0⟩, ⟨b, hrb, hb0⟩⟩ := (h1 : σ.hash.Publishable tr ∧ σ.k.Invariant tr ∧
    σ.ck = kdf1(⟪pub "K1X1", gx σ.re ^ₜ σ.e⟫) ∧ labOk σ.e (ekL (gx σ.e)) tr ∧ labOk σ.s (ltkL (gx σ.s)) tr ∧
    epkOk (gx σ.re) tr ∧ pkOk (gx σ.rs) tr)
  have h2 : msgOk ⟪Handshake_Responder_Recv_3.c4 σ fr⟫ tr := h2
  rw [tup1] at h2
  have hra' : pub "g" ^ₜ σ.re = pub "g" ^ₜ a := hra
  have hrb' : pub "g" ^ₜ σ.rs = pub "g" ^ₜ b := hrb
  obtain ⟨idI, hashI, ckI, kI, eI, reI, sI, rsI, hstI, -, hpi, hpl, -, hkc⟩ := h2.2.1 _ _ _ _ rfl
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Handshake_Responder_Recv_3]⟩⟩
  · rw [eventInv_mkInstance]
    intro a' ha'
    simp only [Handshake_Responder_Recv_3, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · refine ⟨hpi, idI, hashI, ckI, kI, eI, reI, sI, rsI, hpl, hstI, fun trL hc => ?_⟩
      -- the received key is the responder's own `k3`, corrupt only once its Diffie-Hellman part is
      have c1 := k2_corrupt (hkc trL hc)
      have c2 := k1_corrupt c1.1
      rw [hck] at c2
      have c3 := k1_corrupt c2.1
      have ee := c3.2
      have es := c2.2
      have se := c1.2
      try simp only [gx] at ee se es
      rw [hra'] at ee se
      rw [hrb'] at es
      have d1 := dh_corrupt he0.1 ha0.1 ee
      have d2 := dh_corrupt he0.1 hb0.1 es
      have d3 := dh_corrupt hs0.1 ha0.1 se
      rw [he0.2.2, ha0.2.2] at d1
      rw [he0.2.2, hb0.2.2] at d2
      rw [hs0.2.2, ha0.2.2] at d3
      simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join]
      exact ⟨d1, d2.symm, d3.symm⟩
    · trivial
  · have h2' := msgOk_later hle h2
    have hc4 := h2'.1.1
    have hhash := (Bytes.Publishable.mono_fast _ _ _ hle hhash0).1
    have he := labOk_later hle he0
    have hs' := labOk_later hle hs0
    have ha := labOk_later hle ha0
    have hb := labOk_later hle hb0
    have hei := he.2.1
    have hsi := hs'.2.1
    have hre : (pub "g" ^ₜ σ.re).Invariant tr' := by rw [hra']; exact eInv (pubInv _ _) ha.2.1
    have hrs : (pub "g" ^ₜ σ.rs).Invariant tr' := by rw [hrb']; exact eInv (pubInv _ _) hb.2.1
    have hcki : σ.ck.Invariant tr' := by rw [hck]; inv_tac
    intro c hc
    simp only [Handshake_Responder_Recv_3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hPub (by inv_tac), by inv_tac⟩
    · trivial⟩

theorem rtrans_ok : RuleInvF Responder_to_transport_mode (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.HandshakeState_Responder_3 σ.id σ.hash σ.ck σ.k σ.e (gx σ.re) σ.s
    (gx σ.rs)))) (by simp [Responder_to_transport_mode])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.hash.Publishable tr ∧ σ.ck.Invariant tr := h1
  refine ⟨by simp [eventInv_mkInstance, Responder_to_transport_mode, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [Responder_to_transport_mode]⟩⟩
  have hck := Bytes.Invariant.mono_fast _ _ _ hle h1.2
  intro c hc
  simp only [Responder_to_transport_mode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨k1Inv hck, k2Inv hck⟩
  · exact Bytes.Publishable.mono_fast _ _ _ hle h1.1⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_hs_i_ok.toP⟩
  · exact ⟨_, snd1_ok.toP⟩
  · exact ⟨_, recv2_ok.toP⟩
  · exact ⟨_, snd3_ok⟩
  · exact ⟨_, itrans_ok.toP⟩
  · exact ⟨_, init_hs_r_ok.toP⟩
  · exact ⟨_, recv1_ok.toP⟩
  · exact ⟨_, snd2_ok.toP⟩
  · exact ⟨_, recv3_ok.toP⟩
  · exact ⟨_, rtrans_ok.toP⟩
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
  · exact ⟨_, create_initiator_ok.toP⟩
  · exact ⟨_, instr_i1_ok.toP⟩
  · exact ⟨_, instr_i2_ok.toP⟩
  · exact ⟨_, instr_i3_ok.toP⟩
  · exact ⟨_, instr_i4_ok.toP⟩
  · exact ⟨_, instr_i5_ok.toP⟩
  · exact ⟨_, create_responder_ok.toP⟩
  · exact ⟨_, instr_r1_ok.toP⟩
  · exact ⟨_, instr_r2_ok.toP⟩
  · exact ⟨_, instr_r3_ok.toP⟩
  · exact ⟨_, instr_r4_ok.toP⟩
  · exact ⟨_, instr_r5_ok.toP⟩

/-! ## Origin lemmas: a session's initiator handshake chain is stored once -/

-- From `#tamarin_origin_kit` above (D82): here `same_HandshakeState_Initiator_2_0`, through
-- `Create_Initiator`'s fresh `id`.

/-! ## The lemmas -/

/-- **The responder's received secret**: known only once the Diffie-Hellman part of its handshake
    (`ee`, `es`, `se` of its `e`, `s` and the initiator's `re`, `rs`) is revealed. -/
theorem resp_secret {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr)
    {msg e me re peer : Bytes} {claim : Nat}
    (hc : ActionAt tr claim (LAction.user (Action.Secret_K1X1_3_Responder e me re peer msg))) :
    (¬∃ attack, ActionAt tr attack (LAction.K msg : LAction Action)) ∨ (dhR e me re peer).IsCorrupt tr := by
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨-, -, -, hmi, idI, hash, ck, k, eI, reI, sI, rsI, hml, hstI, himp⟩ := act_inv hinv hc
  by_cases hK : ∃ attack, ActionAt trP.erase attack (LAction.K msg : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hmj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hmj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
      hml] at hcj
    obtain ⟨i2, hash', ck', k', e', re', s', rs', hi2, hdh⟩ := hcj
    obtain ⟨i3, hi3⟩ := Stored.later (prefix_erase_le trP claim) hstI
    rw [hes_eq] at hi2 hi3
    have e2 := es_of_build_at trace_disjoint hi2
    have e3 := es_of_build_at trace_disjoint hi3
    obtain ⟨-, -, -, -, rfl, rfl, rfl, rfl⟩ := Fact.HandshakeState_Initiator_2.inj
      (entry_fact_eq (same_HandshakeState_Initiator_2_0 hes hl e2 e3) e2 e3)
    exact himp _ hdh
  · exact .inl hK

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    exact .inr (.inl h1.1)

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.1 with h2 | h2
    · exact .inr (.inl (.inl h2))
    · exact .inr (.inr h2)

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.1 with h2 | h2
    · exact .inr (.inl (.inl (.inl h2)))
    · exact .inr (.inl (.inr h2))

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.1 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inr (.inl (.inl h2))

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.2 with h2 | h2
    · exact .inr (.inl (.inr h2))
    · exact .inr (.inl (.inl h2))

end Proofs

end secrecy_3_passive_K1X1
