/-
  Design document §16 (D70, D73): `key_secrecy`, `identity_hiding`,
  `I_disagreement_implies_Sr_or_SiEi_compromise_and_PSK_compromise` and
  `R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise` of
  `examples/wireguard/wireguard.spthy`, proven with Bob DyLean's methodology, without hypotheses.
  D72 renamed the theory's `verify` to `verify_u`; its `aead/3` has the label library's role
  `aead3` (D73).

  The labels: a static key `ltk` is corrupt once `Reveal_AK('g'^ltk)` is logged, an ephemeral `e`
  once `Reveal_EphK('g'^e)` is, a pre-shared key once `Reveal_PSK` of it is. Hashes and tuples have
  the meet of their arguments' labels, so the responder's chaining key
  `cr6 = h(<h(<h(<h(<h(<h(<h(<h('noise'), pekI, '1'>), pekI^ltkR, '1'>), sisr, '1'>), pekR, '1'>),
  pekI^ekR, '1'>), pkI^ekR, '1'>), psk, '1'>)` is corrupt only if `psk` and the four
  Diffie-Hellman values are; a value `g^(a*b)` is corrupt only if `a` or `b` is. With the
  initiator's `pekI = g^ekI` (from `IKeys`), this gives `key_secrecy`.

  The initiator's identity surrogate is corrupt once the responder's static key or the initiator's
  ephemeral is revealed; the ephemeral is the fresh value generated just before the surrogate
  (`prevFresh`, D62). The AEAD predicate says that an honest ciphertext whose associated data is
  `h(<hii, aead(k, <pkI, s>, a)>)` (the initiator's `ats`) has `hii = h(<h('noise'), 'id', pkR, pekI>)`
  with that label for `s`. A responder that accepted `ats` thus has the initiator's surrogate, or a
  publishable key `kr2`, whose label is corrupt only if `sisr = g^(ltkI*ltkR)` is.

  For the initiator's agreement, a session identifier's usage names the session's pre-shared key and
  static keys (`sessU`; the identifier is never sent), which ties an `'init'` state to the session's
  `F_StateInvariants`; the state records its chaining key and its transcript hash `hi1`. The AEAD
  predicate also says that an honest ciphertext with associated data
  `h(<h(<hi1, pekR>), h(<cr5, psk, '2'>)>)` (the responder's `aempt`) comes with the responder's
  `RKeys(<pkI, pkR, pekI, pekR, psk, h(<cr5, psk, '1'>)>)`, read off the associated data. An initiator
  that accepts `aempt` thus has a matching `RKeys` before it, or a publishable key `ki6`, which needs
  the pre-shared key and `pkR^ekI`, `pkR^ltkI` corrupt.

  For the responder's agreement, a `'transport_unconfirmed'` state records the responder's chaining
  key `cr6`, and the AEAD predicate says that an honest ciphertext with associated data `'0'` (the
  initiator's first transport message) has as key the chaining key `ci6` of an initiator's logged
  `IKeys`. The check `verify_u(data, '0', cr) = true` (with `Eq_testing`) makes `data` such a
  ciphertext under `cr`. Equal chaining keys have equal components, and `g^(a*b) = g^(c*d)` for fresh
  values only if `{a, b} = {c, d}`, so that `IKeys` matches the responder's `RConfirm`; otherwise `cr`
  is publishable, which needs the pre-shared key and `pkI^ekR`, `pkI^ltkR` corrupt.
-/
import Distribution.examples.wireguard.wireguard.SecrecyTheory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace WireGuard

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- `'g'^x`. -/
abbrev gx (x : Bytes) : Bytes := pub "g" ^ₜ x

/-- A static key with the public key `P`: corrupt once `Reveal_AK(P)` is logged. -/
def akL (P : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Reveal_AK P))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- An ephemeral with the public value `E`: corrupt once `Reveal_EphK(E)` is logged. -/
def ekL (E : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Reveal_EphK E))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- A pre-shared key: corrupt once `Reveal_PSK` of it is logged. -/
def pskL (k : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Reveal_PSK k))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The fresh value generated just before the fresh value `v` (D62). -/
def prevFresh (v : Bytes) : Bytes :=
  match v.view? Random.BytesPart.Functor with
  | some r => freshAt (r.timestamp - 1)
  | none => v

theorem prevFresh_freshAt (t : Nat) : prevFresh (freshAt (t + 1)) = freshAt t := by
  simp [prevFresh, freshAt, BytesView.view?_pack]

/-- An identity surrogate `s` for the responder's static public key `P`: corrupt once `P`'s key or
    the initiator's ephemeral (generated just before `s`) is revealed. -/
def surrL (P s : Bytes) : Label := (akL P).join (ekL (gx (prevFresh s)))

/-- The initial hash `h('noise')`. -/
abbrev cii : Bytes := h(pub "noise")

/-- One step of the chaining key. -/
abbrev H (c v : Bytes) : Bytes := h(⟪c, v, pub "1"⟫)

/-- The first hash of a handshake, `hii = h(<cii, 'id', pkR, pekI>)`. -/
abbrev hiiT (pkR pekI : Bytes) : Bytes := h(⟪cii, pub "id", pkR, pekI⟫)

/-- The initiator's transcript hash after its first message, `hi1 = h(<h(<hii, astat>), ats>)`. -/
abbrev hi1T (pkR pekI pkI s kr1 ats : Bytes) : Bytes :=
  h(⟪h(⟪hiiT pkR pekI, aead(kr1, ⟪pkI, s⟫, hiiT pkR pekI)⟫),
    ats⟫)

/-- The associated data of the responder's answer, `hr3 = h(<h(<hr1, pekR>), h(<cr5, psk, '2'>)>)`. -/
abbrev respAD (pkR pekI pkI s kr1 ats pekR cr5 psk : Bytes) : Bytes :=
  h(⟪h(⟪hi1T pkR pekI pkI s kr1 ats, pekR⟫),
    h(⟪cr5, psk, pub "2"⟫)⟫)

/-- The initiator's chaining key `ci6`, for its static key `ltkI`, ephemeral `ekI`, the peer's public
    key `pkR`, the received `pekR` and the pre-shared key. -/
abbrev chainI (ltkI ekI pkR pekR psk : Bytes) : Bytes :=
  H (H (H (H (H (H (H cii (gx ekI)) (pkR ^ₜ ekI)) (pkR ^ₜ ltkI)) pekR) (pekR ^ₜ ekI)) (pekR ^ₜ ltkI)) psk

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  aeadPred key ad _ tr := (∀ x k p s a, ad = [node "h" [⟪x, node "aead" [k, ⟪p, s⟫, a]⟫]] →
    ∃ pkR pekI, x = h(⟪cii, pub "id", pkR, pekI⟫) ∧ pekI = gx (prevFresh s) ∧
      s.WellFormed tr ∧ s.label tr = surrL pkR s) ∧
    (∀ pkR pekI pkI s kr1 ats pekR cr5 psk, ad = [respAD pkR pekI pkI s kr1 ats pekR cr5 psk] →
      ∃ j, ActionAt tr.erase j (LAction.user (Action.RKeys ⟪pkI, pkR, pekI, pekR, psk, H cr5 psk⟫))) ∧
    (ad = [pub "0"] → ∃ j ltkI ekI ltkB pekR psk, isFresh ltkI = true ∧ isFresh ekI = true ∧ isFresh ltkB = true ∧
      key = chainI ltkI ekI (gx ltkB) pekR psk ∧
      ActionAt tr.erase j (LAction.user (Action.IKeys ⟪gx ltkI, gx ltkB, gx ekI, pekR, psk, key⟫)))

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  aeadPred_later := by
    intro _ _ _ k ad m tr1 tr2 _ _ _ hle h
    refine ⟨fun x k p s a had => ?_, fun pkR pekI pkI s kr1 ats pekR cr5 psk had => ?_, fun had => ?_⟩
    · obtain ⟨pkR, pekI, hx, hp, hwf, hl⟩ := h.1 x k p s a had
      exact ⟨pkR, pekI, hx, hp, Bytes.WellFormed.mono s tr1 tr2 hle hwf,
        by rw [← Bytes.label.mono s tr1 tr2 hle hwf]; exact hl⟩
    · obtain ⟨j, hj⟩ := h.2.1 pkR pekI pkI s kr1 ats pekR cr5 psk had
      exact ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩
    · obtain ⟨j, a, b, c, d, e, h1, h2, h3, h4, hj⟩ := h.2.2 had
      exact ⟨j, a, b, c, d, e, h1, h2, h3, h4, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def ltkOk (l : Bytes) (tr : ProofTrace) : Prop := isFresh l = true ∧ l.Invariant tr ∧ l.label tr = akL (gx l)
def ephOk (e : Bytes) (tr : ProofTrace) : Prop := isFresh e = true ∧ e.Invariant tr ∧ e.label tr = ekL (gx e)
def pskOk (k : Bytes) (tr : ProofTrace) : Prop := isFresh k = true ∧ k.Invariant tr ∧ k.label tr = pskL k

theorem labelOk_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : x.Invariant tr1 ∧ x.label tr1 = L) : x.Invariant tr2 ∧ x.label tr2 = L :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

theorem ltkOk_later {l : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltkOk l tr1) : ltkOk l tr2 :=
  ⟨h.1, labelOk_later hle h.2⟩
theorem ephOk_later {l : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ephOk l tr1) : ephOk l tr2 :=
  ⟨h.1, labelOk_later hle h.2⟩
theorem pskOk_later {l : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : pskOk l tr1) : pskOk l tr2 :=
  ⟨h.1, labelOk_later hle h.2⟩

/-- A session's static keys: its own `ltkA`, the peer's `pkB = g^ltkB`, and `sisr = pkB^ltkA`. -/
def statOk (psk ltkA pkB sisr : Bytes) (tr : ProofTrace) : Prop :=
  pskOk psk tr ∧ ltkOk ltkA tr ∧ ∃ ltkB, ltkOk ltkB tr ∧ pkB = gx ltkB ∧ sisr = pkB ^ₜ ltkA

theorem statOk_later {psk ltkA pkB sisr : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : statOk psk ltkA pkB sisr tr1) : statOk psk ltkA pkB sisr tr2 := by
  obtain ⟨h1, h2, ltkB, h3, h4, h5⟩ := h
  exact ⟨pskOk_later hle h1, ltkOk_later hle h2, ltkB, ltkOk_later hle h3, h4, h5⟩

/-- A session identifier's usage names its pre-shared key, its own static key and the peer's public
    key (the identifier is never sent). -/
def sessU (psk ltkA pkB : Bytes) : Usage := { type := "WGSess", tag := "", data := some ⟪psk, ltkA, pkB⟫ }

def idU (id psk ltkA pkB : Bytes) (tr : ProofTrace) : Prop :=
  id.Invariant tr ∧ id.label tr = Label.secret ∧ id.HasUsage (sessU psk ltkA pkB) tr

theorem idU_later {id psk ltkA pkB : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : idU id psk ltkA pkB tr1) :
    idU id psk ltkA pkB tr2 := lift3 hle h

theorem idU_usage {id psk ltkA pkB : Bytes} {tr : ProofTrace} (h : idU id psk ltkA pkB tr) :
    id.usage tr = sessU psk ltkA pkB := by
  rcases h.2.2 with hu | hu
  · exact hu
  · have := corrupt_of_canFlow hu
    rw [h.2.1] at this
    exact this.elim

/-- The responder's chaining key `cr6`. -/
def chainR (pkI pekI pekR psk ltkR ekR : Bytes) : Bytes :=
  H (H (H (H (H (H (H cii pekI) (pekI ^ₜ ltkR)) (pkI ^ₜ ltkR)) pekR)
    (pekI ^ₜ ekR)) (pkI ^ₜ ekR)) psk

/-- A stored state of the session `id`: an `'init'` state's ephemeral is honest, and its chaining key
    and transcript hash are those of the session's keys. -/
def stOk (id st : Bytes) (tr : ProofTrace) : Prop :=
  (∀ sid e c k h, st = ⟪pub "init", sid, e, c, k, h⟫ → ephOk e tr ∧ c.Invariant tr ∧
    ∃ psk ltkA pkB s kr1 ats, idU id psk ltkA pkB tr ∧
      c = H (H (H cii (gx e)) (pkB ^ₜ e)) (pkB ^ₜ ltkA) ∧
      h = hi1T pkB (gx e) (gx ltkA) s kr1 ats) ∧
  (∀ sidR pekI pekR cr, st = ⟪pub "transport_unconfirmed", sidR, pekI, pekR, cr⟫ →
    ∃ psk ltkR pkI ekR, idU id psk ltkR pkI tr ∧ ephOk ekR tr ∧ pekR = gx ekR ∧
      cr = chainR pkI pekI pekR psk ltkR ekR)

theorem stOk_later {id st : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : stOk id st tr1) : stOk id st tr2 := by
  refine ⟨fun sid e c k hh he => ?_, fun sidR pekI pekR cr he => ?_⟩
  · obtain ⟨h1, h2, psk, ltkA, pkB, s, kr1, ats, h3, h4, h5⟩ := h.1 sid e c k hh he
    exact ⟨ephOk_later hle h1, Bytes.Invariant.mono_fast _ _ _ hle h2, psk, ltkA, pkB, s, kr1, ats,
      idU_later hle h3, h4, h5⟩
  · obtain ⟨psk, ltkR, pkI, ekR, h1, h2, h3, h4⟩ := h.2 sidR pekI pekR cr he
    exact ⟨psk, ltkR, pkI, ekR, idU_later hle h1, ephOk_later hle h2, h3, h4⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_AgentKey l => ltkOk l tr
    | .F_AgentPSK k => pskOk k tr
    | .EphKeytoReveal e => ephOk e tr
    | .F_StateInvariants id psk ltkA pkB sisr => statOk psk ltkA pkB sisr tr ∧ idU id psk ltkA pkB tr
    | .L_State id st => stOk id st tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | F_AgentKey l => exact ltkOk_later hle h
    | F_AgentPSK k => exact pskOk_later hle h
    | EphKeytoReveal e => exact ephOk_later hle h
    | F_StateInvariants id psk ltkA pkB sisr => exact ⟨statOk_later hle h.1, idU_later hle h.2⟩
    | L_State id st => exact stOk_later hle h
    | _ => trivial

/-- A responder's keys: honest static keys and ephemeral, and its chaining key. -/
def respOk (pkI pkR pekI pekR psk cr6 : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ltkI ltkR ekR, ltkOk ltkI tr ∧ ltkOk ltkR tr ∧ ephOk ekR tr ∧ pskOk psk tr ∧ pkI = gx ltkI ∧
    pkR = gx ltkR ∧ pekR = gx ekR ∧ cr6 = chainR pkI pekI pekR psk ltkR ekR

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .IKeys t => ∃ pkI pkR pekI pekR psk ck, t = ⟪pkI, pkR, pekI, pekR, psk, ck⟫ ∧
        (∃ e, ephOk e tr ∧ pekI = gx e) ∧
        ((∃ j, ActionAt tr.erase j (LAction.user (Action.RKeys t))) ∨
          ((pskL psk).IsCorrupt tr.erase ∧
            ((akL pkR).IsCorrupt tr.erase ∨ ((akL pkI).IsCorrupt tr.erase ∧ (ekL pekI).IsCorrupt tr.erase))))
    | .RKeys t => ∃ pkI pkR pekI pekR psk ck, t = ⟪pkI, pkR, pekI, pekR, psk, ck⟫ ∧
        respOk pkI pkR pekI pekR psk ck tr
    | .RConfirm t => (∀ a b, LAction.user (Action.Eq a b) ∈ acts → a = b) →
        ∃ pkI pkR pekI pekR psk ck, t = ⟪pkI, pkR, pekI, pekR, psk, ck⟫ ∧
          ((∃ j, ActionAt tr.erase j (LAction.user (Action.IKeys t))) ∨
            ((pskL psk).IsCorrupt tr.erase ∧
              ((akL pkI).IsCorrupt tr.erase ∨ ((akL pkR).IsCorrupt tr.erase ∧ (ekL pekR).IsCorrupt tr.erase))))
    | .Identity_Surrogate s => ∀ pkI pkR pekI pekR psk ck,
        LAction.user (Action.RKeys ⟪pkI, pkR, pekI, pekR, psk, ck⟫) ∈ acts →
          (s.WellFormed tr ∧ s.label tr = surrL pkR s ∧ pekI = gx (prevFresh s)) ∨
            (akL pkI).IsCorrupt tr.erase ∨ (akL pkR).IsCorrupt tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Terms -/

theorem sessU_inj {a b c a' b' c' : Bytes} (h : sessU a b c = sessU a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  simp only [sessU, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem idU_inj {id psk ltkA pkB psk' ltkA' pkB' : Bytes} {tr : ProofTrace} (h : idU id psk ltkA pkB tr)
    (h' : idU id psk' ltkA' pkB' tr) : psk = psk' ∧ ltkA = ltkA' ∧ pkB = pkB' :=
  sessU_inj ((idU_usage h).symm.trans (idU_usage h'))


theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem haead (xs : List Bytes) : app sig "aead" xs = node "aead" xs := app_free sig_known rfl (by decide)

theorem h2_inj {a b a' b' : Bytes} (h : h(⟪a, b⟫) = h(⟪a', b'⟫)) :
    a = a' ∧ b = b' := by
  have h1 := (node_inj ((eh _).symm.trans (h.trans (eh _)))).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact this
theorem h3_inj {a b c a' b' c' : Bytes}
    (h : h(⟪a, b, c⟫) = h(⟪a', b', c'⟫)) : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := (node_inj ((eh _).symm.trans (h.trans (eh _)))).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact this
theorem h4_inj {a b c d a' b' c' d' : Bytes}
    (h : h(⟪a, b, c, d⟫) = h(⟪a', b', c', d'⟫)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := (node_inj ((eh _).symm.trans (h.trans (eh _)))).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact this
theorem aead3_inj {k m a k' m' a' : Bytes} (h : aead(k, m, a) = aead(k', m', a')) :
    k = k' ∧ m = m' ∧ a = a' := by
  have h1 := (node_inj ((haead _).symm.trans (h.trans (haead _)))).2
  simp only [List.cons.injEq, and_true] at h1
  exact h1

theorem view_fresh {x : Bytes} (h : isFresh x = true) : x.view? AppF = none := by
  cases hv : x.view? AppF with
  | none => rfl
  | some v =>
    exfalso
    rw [eq_node_of_view' hv] at h
    simp [isFresh, bytes_disjoint.rnd_node] at h

theorem gx_eq {x : Bytes} (hx : isFresh x = true) : gx x = node "exp" [pub "g", x] := by
  rw [gx, ex]; exact mkExp_atom (bytes_disjoint.app_lit _) (ne_one_of_view (view_fresh hx))

/-- `g^x` for a fresh `x` that satisfies its invariant is publishable. -/
theorem gx_pub {x : Bytes} {tr : ProofTrace} (hx : isFresh x = true) (hi : x.Invariant tr) : (gx x).Publishable tr := by
  rw [gx_eq hx]
  exact exp_atom_publishable (pub_publishable "g" tr) hi (dhFactors_of_none (view_fresh hx))

theorem exp_Inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [ex]; exact mkExp_Invariant ha hb

theorem hash_Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : h(x).Invariant tr := by
  rw [eh]; exact (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

theorem tuple_Inv {xs : List Bytes} {tr : ProofTrace} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Invariant tr) :
    (tuple sig xs).Invariant tr := tuple_Invariant sig_known rfl hne h

/-- A hash is corrupt only if its argument is. -/
theorem hash_corrupt {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (h(x).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL := by
  rw [eh, node_label] at h
  unfold labelRule at h
  rw [if_neg (by decide)] at h
  rcases h with (h | h) | h
  · exact h.elim
  · exact h
  · exact h.elim

/-- A hash of a tuple is corrupt only if each component is. -/
theorem htuple_corrupt {xs : List Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (h(tuple sig xs).label tr).IsCorrupt trL) : ∀ a ∈ xs, (a.label tr).IsCorrupt trL :=
  tuple_corrupt sig_known rfl (hash_corrupt h)

theorem H_corrupt {c v : Bytes} {tr : ProofTrace} {trL : ExecTrace} (h : ((H c v).label tr).IsCorrupt trL) :
    (c.label tr).IsCorrupt trL ∧ (v.label tr).IsCorrupt trL :=
  ⟨htuple_corrupt h c (by simp), htuple_corrupt h v (by simp)⟩

theorem H_Inv {c v : Bytes} {tr : ProofTrace} (hc : c.Invariant tr) (hv : v.Invariant tr) : (H c v).Invariant tr :=
  hash_Inv (tuple_Inv (by simp) (by simp [hc, hv, (pub_publishable "1" tr).1]))

/-- `(g^b)^a` is corrupt only if `a` or `b` is, for fresh `a`, `b`. -/
theorem dh_corrupt {a b : Bytes} {tr : ProofTrace} {trL : ExecTrace} (ha : isFresh a = true) (hb : isFresh b = true)
    (h : ((gx b ^ₜ a).label tr).IsCorrupt trL) :
    (a.label tr).IsCorrupt trL ∨ (b.label tr).IsCorrupt trL := by
  obtain ⟨x, y, hM⟩ := mult_node_of_atoms (view_fresh hb) (view_fresh ha)
  rw [gx_eq hb, ex, mkExp_exp (ne_one_of_view (view_fresh ha)) (by rw [hM]; exact node_ne_one_of (by decide))] at h
  exact exp_mult_corrupt (dhFactors_of_none (view_fresh ha)) (dhFactors_of_none (view_fresh hb)) h

theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

theorem pub_ne_tuple {s : String} {a b : Bytes} {r : List Bytes} (h : pub s = tuple sig (a :: b :: r)) : False := by
  rw [tuple_cons sig_known rfl] at h; exact pub_ne_node h

/-- `stOk` for a state that is not an `'init'` tuple. -/
theorem stOk_head {s : String} {x : Bytes} {r : List Bytes} (hs : s ≠ "init" ∧ s ≠ "transport_unconfirmed")
    (id : Bytes) (tr : ProofTrace) : stOk id (tuple sig (pub s :: x :: r)) tr :=
  ⟨fun _ _ _ _ _ he => absurd (pub_eq_pub.1 (tuple_head he)) hs.1,
    fun _ _ _ _ he => absurd (pub_eq_pub.1 (tuple_head he)) hs.2⟩

/-- Tuples with different tags differ. -/
theorem pub_ne_pub_tuple {s t : String} {x y : Bytes} {r r' : List Bytes}
    (h : tuple sig (pub s :: x :: r) = tuple sig (pub t :: y :: r')) (hst : s ≠ t) : False :=
  hst (pub_eq_pub.1 (tuple_head h))

theorem ad0_hash {x : Bytes} (h : [h(x)] = [pub "0"]) : False := by
  simp only [List.cons.injEq, and_true] at h
  exact pub_ne_node (h.symm.trans (eh _))

theorem logged_unique {tr : ExecTrace} {r1 r2 : RuleInstance Action} {i : Nat}
    (h1 : tr.EventLoggedAt r1 i) (h2 : tr.EventLoggedAt r2 i) : r1 = r2 := by
  rw [Trace.eventLoggedAt_iff_eventAt?_eq_some] at h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem prevFresh_fr {L : Nat} : prevFresh (freshAt (L + 2)) = freshAt (L + 1) := prevFresh_freshAt (L + 1)

/-! ### Diffie-Hellman equations (as in `Distribution/examples/wireguard/wireguard/WireguardProofs.lean`) -/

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

/-! ### The check `verify_u(data, '0', cr) = true` -/

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "decrypt" [.app "aead" [.var 0, .var 1, .var 2], .var 0], .var 1⟩,
    ⟨.app "verify_u" [.app "aead" [.var 0, .var 1, .var 2], .var 2, .var 0], .app "true" []⟩] := rfl

theorem rewrite_verifyu {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "verify_u" [.app "aead" [.var 0, .var 1, .var 2], .var 2, .var 0],
      .app "true" []⟩ f args = some b) :
    ∃ k p a, args = [node "aead" [k, p, a], a, k] := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [a1, a2, a3], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain ⟨s3, h5, h6⟩ := matchEquationTerms_cons h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hlx := matchEquationTerms_length hxs
      match xs, hlx, hxs with
      | [k, p, a], _, hxs =>
        obtain ⟨t1, ht1, ht2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, ht3, ht4⟩ := matchEquationTerms_cons ht2
        obtain ⟨t3, ht5, ht6⟩ := matchEquationTerms_cons ht4
        obtain rfl := matchEquationTerms_nil ht6
        rcases matchEquationTerm_var ht1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl1
        rcases matchEquationTerm_var ht3 with ⟨hl2, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl2
        rcases matchEquationTerm_var ht5 with ⟨hl3, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl3
        rcases matchEquationTerm_var h3 with ⟨hl4, rfl⟩ | ⟨hl4, -⟩
        rotate_left
        · simp [List.lookup] at hl4
        simp [List.lookup] at hl4
        subst hl4
        rcases matchEquationTerm_var h5 with ⟨hl5, rfl⟩ | ⟨hl5, -⟩
        rotate_left
        · simp [List.lookup] at hl5
        simp [List.lookup] at hl5
        subst hl5
        exact ⟨k, p, a, rfl⟩
  · simp at h

/-- A check `verify_u(x, a, k) = true`: `x` is an AEAD ciphertext under `k` with associated data `a`. -/
theorem app_verifyu_true {x a k : Bytes} (h : verify_u(x, a, k) = true()) : ∃ p, x = node "aead" [k, p, a] := by
  have ht : true() = node "true" [] := app_free sig_known rfl (by decide)
  rw [ht] at h
  have hms : (sig.multiset && "verify_u" == "union" || sig.dh && Semantics.Signature.dhSyms.contains "verify_u") = false :=
    rfl
  obtain ⟨hms1, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app at h
  simp only [not_union hms1, hdh, Bool.false_eq_true, ↓reduceIte] at h
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "verify_u" [x, a, k]) with
  | none => rw [hfs] at h; exact absurd (node_inj h).1 (by decide)
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rw [sig_rules] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals try (have := rewrite_root rfl hrw; simp at this; done)
    obtain ⟨k', p, a', he⟩ := rewrite_verifyu hrw
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨p, rfl⟩

/-! ## The rules keep the invariant -/

theorem agentKeyGen_ok : RuleInvF AgentKeyGen (fun _ _ => (fun v => akL (gx v), Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, AgentKeyGen, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf := (hfresh 0 (by decide)).1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [AgentKeyGen, List.mem_singleton] at hc
    subst hc
    exact ⟨hf, h0.1, h0.2.1⟩
  · intro o ho
    simp only [AgentKeyGen, List.mem_singleton] at ho
    subst ho
    exact gx_pub hf h0.1⟩

theorem pskKeyGen_ok : RuleInvF PSKKeyGen (fun _ _ => (fun v => pskL v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, PSKKeyGen, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf := (hfresh 0 (by decide)).1
  refine ⟨?_, by simp [PSKKeyGen]⟩
  intro c hc
  simp only [PSKKeyGen, List.mem_singleton] at hc
  subst hc
  exact ⟨hf, h0.1, h0.2.1⟩⟩

theorem pskReveal_ok : RuleInvF PSK_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.F_AgentPSK σ.k))) (by simp [PSK_reveal])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : pskOk σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, PSK_reveal, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [PSK_reveal], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [PSK_reveal, List.mem_singleton] at ho
  subst ho
  have hk' := pskOk_later hle hk
  refine ⟨hk'.2.1, ?_⟩
  rw [hk'.2.2]
  intro trL hL _
  exact ⟨j, actionAt_later hL (hj _ (by simp [PSK_reveal]))⟩⟩

theorem akReveal_ok : RuleInvF AgentKey_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.k))) (by simp [AgentKey_reveal])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : ltkOk σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, AgentKey_reveal, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [AgentKey_reveal], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [AgentKey_reveal, List.mem_singleton] at ho
  subst ho
  have hk' := ltkOk_later hle hk
  refine ⟨hk'.2.1, ?_⟩
  rw [hk'.2.2]
  intro trL hL _
  exact ⟨j, actionAt_later hL (hj _ (by simp [AgentKey_reveal]))⟩⟩

theorem ekReveal_ok : RuleInvF EphKey_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.EphKeytoReveal σ.k))) (by simp [EphKey_reveal])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : ephOk σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, EphKey_reveal, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [EphKey_reveal], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [EphKey_reveal, List.mem_singleton] at ho
  subst ho
  have hk' := ephOk_later hle hk
  refine ⟨hk'.2.1, ?_⟩
  rw [hk'.2.2]
  intro trL hL _
  exact ⟨j, actionAt_later hL (hj _ (by simp [EphKey_reveal]))⟩⟩

theorem addPk_ok : RuleInvF AddPublicKey
    (fun σ _ => (fun _ => Label.secret, sessU σ.psk σ.ltkA (gx σ.ltkB))) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have hA := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [AddPublicKey])
  have hB := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [AddPublicKey])
  have hP := hprems (Prem.persistent (LFact.user (Fact.F_AgentPSK σ.psk))) (by simp [AddPublicKey])
  simp only [Prem.fact, stateInv_user] at hA hB hP
  have hA : ltkOk σ.ltkA tr := hA
  have hB : ltkOk σ.ltkB tr := hB
  have hP : pskOk σ.psk tr := hP
  refine ⟨by simp [eventInv_mkInstance, AddPublicKey, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [AddPublicKey]⟩⟩
  have hid : idU fr[0] σ.psk σ.ltkA (gx σ.ltkB) tr' := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [AddPublicKey, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨fun _ _ _ _ _ he => (pub_ne_tuple he).elim, fun _ _ _ _ he => (pub_ne_tuple he).elim⟩
  · exact ⟨⟨pskOk_later hle hP, ltkOk_later hle hA, σ.ltkB, ltkOk_later hle hB, rfl, rfl⟩, hid⟩⟩
theorem aead_role : AppRoles.role "aead" = some .aead3 := rfl

theorem aead_shape (k m a : Bytes) : shape "aead" [k, m, a] = .aead k m [a] := by
  rw [shape_role aead_role (by decide)]; rfl

/-- An honest ciphertext `aead(k, m, a)`, or one of publishable `m` and `k`, is publishable. -/
theorem aead_pub {k m a : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hm : m.Invariant tr) (ha : a.Invariant tr)
    (h : ((m.label tr).CanFlow (k.label tr) tr.erase ∧ AppPreds.aeadPred k [a] m tr) ∨
      (m.Publishable tr ∧ k.Publishable tr)) : aead(k, m, a).Publishable tr := by
  rw [haead]
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hm, ha], by rw [aead_shape]; exact h⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide), aead_shape]
  exact Label.canFlow_refl _ _

/-- A received ciphertext `aead(k, m, a)`. -/
theorem aead_inv {k m a : Bytes} {tr : ProofTrace} (h : aead(k, m, a).Publishable tr) :
    ((m.label tr).CanFlow (k.label tr) tr.erase ∧ AppPreds.aeadPred k [a] m tr) ∨
      (m.Publishable tr ∧ k.Publishable tr) := by
  have hi := h.1
  rw [haead, node_Invariant, aead_shape] at hi
  exact hi.2

/-- The first two clauses of the AEAD predicate for a public associated data. -/
theorem aeadPred_pub {s : String} {tr : ProofTrace} :
    (∀ x k p s' a, [pub s] = [node "h" [⟪x, node "aead" [k, ⟪p, s'⟫, a]⟫]] →
      ∃ pkR pekI, x = h(⟪cii, pub "id", pkR, pekI⟫) ∧ pekI = gx (prevFresh s') ∧
        s'.WellFormed tr ∧ s'.label tr = surrL pkR s') ∧
    (∀ pkR pekI pkI s' kr1 ats pekR cr5 psk, [pub s] = [respAD pkR pekI pkI s' kr1 ats pekR cr5 psk] →
      ∃ j, ActionAt tr.erase j (LAction.user (Action.RKeys ⟪pkI, pkR, pekI, pekR, psk, H cr5 psk⟫))) := by
  refine ⟨fun x k p s' a had => ?_, fun pkR pekI pkI s' kr1 ats pekR cr5 psk had => ?_⟩
  · simp only [List.cons.injEq, and_true] at had
    exact (pub_ne_node had).elim
  · simp only [List.cons.injEq, and_true] at had
    exact (pub_ne_node (had.trans (eh _))).elim

theorem complete_ok : RuleInvF Handshake_Complete (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hst := hprems (Prem.linear (LFact.user (Fact.L_State σ.id
    ⟪pub "init", σ.sidI, σ.ekI, σ.ci2, σ.ki2, σ.hi1⟫))) (by simp [Handshake_Complete])
  have hsi := hprems (Prem.persistent (LFact.user (Fact.F_StateInvariants σ.id σ.psk σ.ltkI σ.pkR σ.sisr)))
    (by simp [Handshake_Complete])
  simp only [Prem.fact, stateInv_user] at hst hsi
  have hst : stOk σ.id ⟪pub "init", σ.sidI, σ.ekI, σ.ci2, σ.ki2, σ.hi1⟫ tr := hst
  have hsi : statOk σ.psk σ.ltkI σ.pkR σ.sisr tr ∧ idU σ.id σ.psk σ.ltkI σ.pkR tr := hsi
  obtain ⟨he, hc2, psk', ltkA, pkB, s, kr1, ats, hidu, hci2, hhi1⟩ := hst.1 _ _ _ _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := idU_inj hidu hsi.2
  have hin := hprems _ (List.getElem_mem (l := Handshake_Complete.prems σ fr) (n := 3) (by simp [Handshake_Complete]))
  simp only [Handshake_Complete, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact, stateInv_In] at hin
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Handshake_Complete, List.mem_singleton] at ha
    subst ha
    refine ⟨_, _, _, _, _, _, rfl, ⟨σ.ekI, he, rfl⟩, ?_⟩
    have hm := tuple_args_publishable sig_known rfl hin (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
    obtain ⟨-, -, -, -, hae, -, -⟩ := hm
    rcases aead_inv hae with ⟨-, hap⟩ | ⟨-, hkp⟩
    · left
      exact hap.2.1 σ.pkR (gx σ.ekI) (gx σ.ltkI) s kr1 ats σ.pekR
        (H (H (H σ.ci2 σ.pekR) ((σ.pekR) ^ₜ (σ.ekI))) ((σ.pekR) ^ₜ (σ.ltkI))) σ.psk
        (by (try dsimp only [Handshake_Complete.aempt, Handshake_Complete.ci3, Handshake_Complete.ci4, Handshake_Complete.ci5, Handshake_Complete.ci6, Handshake_Complete.eier, Handshake_Complete.hi2, Handshake_Complete.hi3, Handshake_Complete.hit, Handshake_Complete.ki6, Handshake_Complete.m2, Handshake_Complete.mtr, Handshake_Complete.pekI, Handshake_Complete.pkI, Handshake_Complete.sier]; rw [hhi1]))
    · right
      have hc := corrupt_of_canFlow hkp.2
      obtain ⟨hpsk, hI, ltkB, hB, hP, -⟩ := hsi.1
      have hps := htuple_corrupt hc σ.psk (by simp)
      have hc5 := htuple_corrupt hc _ (List.mem_cons_self ..)
      rw [hpsk.2.2] at hps
      have hc2c := (H_corrupt (H_corrupt (H_corrupt hc5).1).1).1
      rw [hci2] at hc2c
      obtain ⟨hc1, hsisr⟩ := H_corrupt hc2c
      have heisr := (H_corrupt hc1).2
      rw [hP] at hsisr heisr
      refine ⟨hps, ?_⟩
      rcases dh_corrupt hI.1 hB.1 hsisr with h1 | h1 <;> rcases dh_corrupt he.1 hB.1 heisr with h2 | h2
      · rw [hI.2.2] at h1; rw [he.2.2] at h2; exact .inr ⟨h1, h2⟩
      · rw [hB.2.2, ← hP] at h2; exact .inl h2
      · rw [hB.2.2, ← hP] at h1; exact .inl h1
      · rw [hB.2.2, ← hP] at h1; exact .inl h1
  · intro c hc
    simp only [Handshake_Complete, List.mem_singleton] at hc
    subst hc
    exact stOk_head (by decide) _ tr'
  · intro o ho
    simp only [Handshake_Complete, List.mem_singleton] at ho
    subst ho
    have hin' := Bytes.Publishable.mono_fast _ _ _ hle hin
    have hsR := tuple_args_publishable sig_known rfl hin' (by simp) σ.sidR (by simp)
    have hpR := tuple_args_publishable sig_known rfl hin' (by simp) σ.pekR (by simp)
    have he' := ephOk_later hle he
    have hsi' := statOk_later hle hsi.1
    have hc2' := Bytes.Invariant.mono_fast _ _ _ hle hc2
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨pub_publishable _ _, hsR, ?_⟩
    have hk : h(⟪h(⟪h(⟪app sig "h"
        [⟪σ.ci2, σ.pekR, pub "1"⟫], (σ.pekR) ^ₜ (σ.ekI), pub "1"⟫),
        (σ.pekR) ^ₜ (σ.ltkI), pub "1"⟫), σ.psk, pub "1"⟫).Invariant tr' :=
      H_Inv (H_Inv (H_Inv (H_Inv hc2' hpR.1) (exp_Inv hpR.1 he'.2.1)) (exp_Inv hpR.1 hsi'.2.1.2.1)) hsi'.1.2.1
    refine aead_pub hk (pub_publishable _ _).1 (pub_publishable _ _).1
      (.inl ⟨publishable_canFlow (pub_publishable "message" tr') _, ?_, ?_, fun _ => ?_⟩)
    · exact aeadPred_pub.1
    · exact aeadPred_pub.2
    obtain ⟨-, hI, ltkB, hB, hP, -⟩ := hsi.1
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    refine ⟨j, σ.ltkI, σ.ekI, ltkB, σ.pekR, σ.psk, hI.1, he.1, hB.1, ?_, ?_⟩
    · dsimp only [Handshake_Complete.ci6, Handshake_Complete.ci5, Handshake_Complete.ci4, Handshake_Complete.ci3,
        Handshake_Complete.eier, Handshake_Complete.sier]
      rw [hci2, hP]
    · have hIK := hj _ (List.mem_singleton_self _)
      rw [hP] at hIK
      exact hIK⟩
theorem confirm_ok : RuleInvF R_ConfirmedTransportMessage (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hst := hprems (Prem.linear (LFact.user (Fact.L_State σ.id
    ⟪pub "transport_unconfirmed", σ.sidR, σ.pekI, σ.pekR, σ.cr⟫))) (by simp [R_ConfirmedTransportMessage])
  have hsi := hprems (Prem.persistent (LFact.user (Fact.F_StateInvariants σ.id σ.psk σ.ltkR σ.pkI σ.sisr)))
    (by simp [R_ConfirmedTransportMessage])
  simp only [Prem.fact, stateInv_user] at hst hsi
  have hst : stOk σ.id ⟪pub "transport_unconfirmed", σ.sidR, σ.pekI, σ.pekR, σ.cr⟫ tr := hst
  have hsi : statOk σ.psk σ.ltkR σ.pkI σ.sisr tr ∧ idU σ.id σ.psk σ.ltkR σ.pkI tr := hsi
  obtain ⟨psk0, ltkR0, pkI0, ekR, hidu, he, hpR, hcr⟩ := hst.2 _ _ _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := idU_inj hidu hsi.2
  obtain ⟨hpsk, hR, ltkB0, hB0, hP, -⟩ := hsi.1
  have hin := hprems _ (List.getElem_mem (l := R_ConfirmedTransportMessage.prems σ fr) (n := 3)
    (by simp [R_ConfirmedTransportMessage]))
  simp only [R_ConfirmedTransportMessage, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact,
    stateInv_In] at hin
  have hdp := tuple_args_publishable sig_known rfl hin (by simp) σ.data (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [R_ConfirmedTransportMessage]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_ConfirmedTransportMessage, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro heq
      have hv := heq (verify_u(σ.data, pub "0", σ.cr)) true() (by simp [R_ConfirmedTransportMessage])
      obtain ⟨p, hd⟩ := app_verifyu_true hv
      rw [hd, ← haead] at hdp
      refine ⟨_, _, _, _, _, _, rfl, ?_⟩
      rcases aead_inv hdp with ⟨-, hap⟩ | ⟨-, hkp⟩
      · left
        obtain ⟨j, ltkI, ekI, ltkB, pekR', psk', hfI, hfE, hfB, hkey, hj⟩ := hap.2.2 rfl
        have e := hcr.symm.trans hkey
        unfold chainR at e
        obtain ⟨e5, e_psk, -⟩ := h3_inj e
        obtain ⟨e4, e_sier, -⟩ := h3_inj e5
        obtain ⟨e3, -, -⟩ := h3_inj e4
        obtain ⟨e2, e_pekR, -⟩ := h3_inj e3
        obtain ⟨e1, e_sisr, -⟩ := h3_inj e2
        obtain ⟨e0, -, -⟩ := h3_inj e1
        obtain ⟨-, e_pekI, -⟩ := h3_inj e0
        subst e_psk e_pekR
        rw [hP] at e_sisr e_sier ⊢
        rw [e_pekI]
        rcases dh2 (da_fresh hB0.1) (da_fresh hR.1) (da_fresh hfB) (da_fresh hfI) e_sisr with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hpR] at e_sier
          have hBR : ltkB0 = σ.ltkR := by
            rcases dh2 (da_fresh hB0.1) (da_fresh he.1) (da_fresh he.1) (da_fresh hR.1) e_sier with
              ⟨h1, h2⟩ | ⟨h1, -⟩
            · exact h1.trans h2
            · exact h1
          rw [hBR] at hj ⊢
          exact ⟨j, hj⟩
        · exact ⟨j, hj⟩
      · right
        have hc := corrupt_of_canFlow hkp.2
        rw [hcr] at hc
        unfold chainR at hc
        obtain ⟨hc5, hps⟩ := H_corrupt hc
        obtain ⟨hc4, hsier⟩ := H_corrupt hc5
        obtain ⟨hc3, -⟩ := H_corrupt hc4
        obtain ⟨hc2, -⟩ := H_corrupt hc3
        obtain ⟨-, hsisr⟩ := H_corrupt hc2
        rw [hpsk.2.2] at hps
        rw [hP] at hsier hsisr
        refine ⟨hps, ?_⟩
        rcases dh_corrupt he.1 hB0.1 hsier with h1 | h1
        · rcases dh_corrupt hR.1 hB0.1 hsisr with h2 | h2
          · rw [he.2.2, ← hpR] at h1; rw [hR.2.2] at h2; exact .inr ⟨h2, h1⟩
          · rw [hB0.2.2, ← hP] at h2; exact .inl h2
        · rw [hB0.2.2, ← hP] at h1; exact .inl h1
    · trivial
  intro c hc
  simp only [R_ConfirmedTransportMessage, List.mem_singleton] at hc
  subst hc
  exact stOk_head (by decide) _ tr'⟩

/-- The initiator's first message: its `astat` and `ats` are publishable. -/
theorem init_msg_pub {tr : ProofTrace} {e s P ltkB ltkI sisr ts : Bytes} (he : ephOk e tr) (hsf : isFresh s = true)
    (hsi : s.Invariant tr) (hsl : s.label tr = surrL P s) (hprev : prevFresh s = e) (hB : ltkOk ltkB tr)
    (hP : P = gx ltkB) (hI : ltkOk ltkI tr) (hsisr : sisr = P ^ₜ ltkI) (hts : ts.Publishable tr) :
    let pekI := gx e
    let hii := h(⟪cii, pub "id", P, pekI⟫)
    let ci0 := H cii pekI
    let eisr := P ^ₜ e
    let ki1 := h(⟪ci0, eisr, pub "2"⟫)
    let astat := aead(ki1, ⟪gx ltkI, s⟫, hii)
    let ki2 := h(⟪H ci0 eisr, sisr, pub "2"⟫)
    astat.Publishable tr ∧ aead(ki2, ts, h(⟪hii, astat⟫)).Publishable tr := by
  intro pekI hii ci0 eisr ki1 astat ki2
  have hpe : pekI.Publishable tr := gx_pub he.1 he.2.1
  have hPp : P.Publishable tr := hP ▸ gx_pub hB.1 hB.2.1
  have hpI : (gx ltkI).Publishable tr := gx_pub hI.1 hI.2.1
  have hcii : cii.Invariant tr := hash_Inv (pub_publishable _ _).1
  have hhii : hii.Invariant tr := hash_Inv (tuple_Inv (by simp) (by simp [hcii, (pub_publishable "id" tr).1, hPp.1, hpe.1]))
  have hci0 : ci0.Invariant tr := H_Inv hcii hpe.1
  have heisr : eisr.Invariant tr := exp_Inv hPp.1 he.2.1
  have hki1 : ki1.Invariant tr := hash_Inv (tuple_Inv (by simp) (by simp [hci0, heisr, (pub_publishable "2" tr).1]))
  have hsisr : sisr.Invariant tr := hsisr ▸ exp_Inv hPp.1 hI.2.1
  have hki2 : ki2.Invariant tr :=
    hash_Inv (tuple_Inv (by simp) (by simp [H_Inv hci0 heisr, hsisr, (pub_publishable "2" tr).1]))
  have hm : ⟪gx ltkI, s⟫.Invariant tr := tuple_Inv (by simp) (by simp [hpI.1, hsi])
  have hast : astat.Publishable tr := by
    refine aead_pub hki1 hm hhii (.inl ⟨?_, ?_⟩)
    · refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨publishable_canFlow hpI _, ?_⟩
      intro trL _ hc
      have h1 := htuple_corrupt hc eisr (by simp)
      have h2 : ((gx ltkB ^ₜ e).label tr).IsCorrupt trL := hP ▸ h1
      rw [hsl]
      rcases dh_corrupt he.1 hB.1 h2 with h | h
      · rw [he.2.2] at h; exact .inr (by rw [hprev]; exact h)
      · rw [hB.2.2] at h; exact .inl (by rw [hP]; exact h)
    · refine ⟨fun x k p s' a had => ?_, fun pkR' pekI' pkI' s' kr1' ats' pekR' cr5' psk' had => ?_,
        fun had => (ad0_hash had).elim⟩
      · simp only [List.cons.injEq, and_true] at had
        have h1 := (node_inj (had.symm.trans (eh _))).2
        simp only [List.cons.injEq, and_true] at h1
        rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h1
        have h2 := (node_inj h1).2
        simp only [List.cons.injEq, and_true] at h2
        rw [tuple_cons sig_known rfl] at h2
        have := (node_inj h2.2).1
        simp at this
      · simp only [List.cons.injEq, and_true] at had
        have h1 := (node_inj ((eh _).symm.trans (had.trans (eh _)))).2
        simp only [List.cons.injEq, and_true] at h1
        rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h1
        have h2 := (node_inj h1).2
        simp only [List.cons.injEq, and_true] at h2
        rw [tuple_cons sig_known rfl] at h2
        have := (node_inj (h2.2.trans (eh _))).1
        simp at this
  refine ⟨hast, aead_pub hki2 hts.1 (hash_Inv (tuple_Inv (by simp) (by simp [hhii, hast.1])))
    (.inl ⟨publishable_canFlow hts _, fun x k p s' a had => ?_, fun pkR' pekI' pkI' s' kr1' ats' pekR' cr5' psk' had => ?_,
      fun had => (ad0_hash had).elim⟩)⟩
  rotate_left
  · simp only [List.cons.injEq, and_true] at had
    have h1 := (node_inj ((eh _).symm.trans (had.trans (eh _)))).2
    simp only [List.cons.injEq, and_true] at h1
    have h2 := tuple_inj sig_known rfl (by simp) h1
    simp only [List.cons.injEq, and_true] at h2
    have := (node_inj ((haead _).symm.trans (h2.2.trans (eh _)))).1
    simp at this
  simp only [List.cons.injEq, and_true] at had
  have h1 := (node_inj (had.symm.trans (eh _))).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at h2
  obtain ⟨rfl, h3⟩ := h2
  have h4 := (node_inj (h3.trans (haead _))).2
  simp only [List.cons.injEq, and_true] at h4
  obtain ⟨-, h5, -⟩ := h4
  have h6 := tuple_inj sig_known rfl (by simp) h5
  simp only [List.cons.injEq, and_true] at h6
  obtain ⟨-, rfl⟩ := h6
  exact ⟨P, pekI, rfl, by rw [hprev], Bytes.wellFormed_of_invariant _ _ hsi, hsl⟩

theorem init_ok : RuleInvF Handshake_Init
    (fun σ i => (if i = 1 then fun v => ekL (gx v) else if i = 2 then fun v => surrL σ.pkR v else fun _ => Label.pub,
      Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hsi := hprems (Prem.persistent (LFact.user (Fact.F_StateInvariants σ.id σ.psk σ.ltkI σ.pkR σ.sisr)))
    (by simp [Handshake_Init])
  simp only [Prem.fact, stateInv_user] at hsi
  have hsi : statOk σ.psk σ.ltkI σ.pkR σ.sisr tr ∧ idU σ.id σ.psk σ.ltkI σ.pkR tr := hsi
  refine ⟨by simp [eventInv_mkInstance, Handshake_Init, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have h2 := lift3 hle (hfr 2 (by decide))
  have hf0 := hfresh 0 (by decide)
  have hf1 := hfresh 1 (by decide)
  have hf2 := hfresh 2 (by decide)
  have he : ephOk fr[1] tr' := ⟨hf1.1, h1.1, h1.2.1⟩
  have hprev : prevFresh fr[2] = fr[1] := by rw [hf2.2, hf1.2]; exact prevFresh_freshAt _
  have hsl : fr[2].label tr' = surrL σ.pkR fr[2] := h2.2.1
  have hid := idU_later hle hsi.2
  have hsi' := statOk_later hle hsi.1
  obtain ⟨hpsk, hI, ltkB, hB, hP, hsisr⟩ := hsi'
  have hm := init_msg_pub he hf2.1 h2.1 hsl hprev hB hP hI hsisr (isPub_publishable hwf.2.2.2.2.2.2.1 tr')
  have hpe : (gx fr[1]).Publishable tr' := gx_pub he.1 he.2.1
  have hPp : σ.pkR.Publishable tr' := hP ▸ gx_pub hB.1 hB.2.1
  have hci2 : (H (H (H cii (gx fr[1])) ((σ.pkR) ^ₜ (fr[1]))) σ.sisr).Invariant tr' :=
    H_Inv (H_Inv (H_Inv (hash_Inv (pub_publishable _ _).1) hpe.1) (exp_Inv hPp.1 he.2.1))
      (hsisr ▸ exp_Inv hPp.1 hI.2.1)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Handshake_Init, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · refine ⟨fun sid e' c' k h hst => ?_, fun sidR pekI pekR cr he => (pub_ne_pub_tuple he (by decide)).elim⟩
      have := tuple_inj sig_known rfl (by simp) hst
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, -, rfl, rfl, -, rfl⟩ := this
      exact ⟨he, hci2, σ.psk, σ.ltkI, σ.pkR, _, _, _, hid, by (try dsimp only [Handshake_Init.astat, Handshake_Init.ats, Handshake_Init.ci0, Handshake_Init.ci1, Handshake_Init.ci2, Handshake_Init.cii, Handshake_Init.eisr, Handshake_Init.ekI, Handshake_Init.hi0, Handshake_Init.hi1, Handshake_Init.hii, Handshake_Init.ki1, Handshake_Init.ki2, Handshake_Init.m1, Handshake_Init.pekI, Handshake_Init.pkI, Handshake_Init.pkISurrogate, Handshake_Init.sidI]; rw [hsisr]), rfl⟩
    · trivial
    · exact he
  · intro o ho
    simp only [Handshake_Init, List.mem_singleton] at ho
    subst ho
    have hp0 : fr[0].Publishable tr' := ⟨h0.1, by rw [h0.2.1]; exact Label.canFlow_refl _ _⟩
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hp0, hpe, hm.1, hm.2,
      isPub_publishable hwf.2.2.2.2.2.2.2.1 tr', isPub_publishable hwf.2.2.2.2.2.2.2.2 tr'⟩⟩

/-- The responder's answer `aempt` is publishable. -/
theorem resp_msg_pub {tr : ProofTrace} {pekI ltkR pkI sisr ekR psk cr0 eisr cr5 hri astat hr0 ats kr1 sur : Bytes}
    {j : Nat} (hpe : pekI.Publishable tr) (hR : ltkOk ltkR tr) (hpI : pkI.Publishable tr) (hsisr : sisr.Invariant tr)
    (he : ephOk ekR tr) (hpsk : pskOk psk tr) (hast : astat.Publishable tr) (hats : ats.Publishable tr)
    (hcr0 : cr0 = H cii pekI) (heisr : eisr = pekI ^ₜ ltkR)
    (hcr5 : cr5 = H (H (H (H (H cr0 eisr) sisr) (gx ekR)) (pekI ^ₜ ekR)) (pkI ^ₜ ekR))
    (hhri : hri = h(⟪cii, pub "id", gx ltkR, pekI⟫))
    (hhr0 : hr0 = h(⟪hri, astat⟫))
    (hast_eq : astat = aead(kr1, ⟪pkI, sur⟫, hri))
    (hRK : ActionAt tr.erase j (LAction.user (Action.RKeys ⟪pkI, gx ltkR, pekI, gx ekR, psk, H cr5 psk⟫))) :
    aead(h(⟪cr5, psk, pub "3"⟫), pub "e",
      h(⟪h(⟪h(⟪hr0, ats⟫), gx ekR⟫),
        h(⟪cr5, psk, pub "2"⟫)⟫)).Publishable tr := by
  have hcii : cii.Invariant tr := hash_Inv (pub_publishable _ _).1
  have hc0 : cr0.Invariant tr := hcr0 ▸ H_Inv hcii hpe.1
  have hgR : (gx ekR).Publishable tr := gx_pub he.1 he.2.1
  have hei : eisr.Invariant tr := heisr ▸ exp_Inv hpe.1 hR.2.1
  have hc5 : cr5.Invariant tr := hcr5 ▸ H_Inv (H_Inv (H_Inv (H_Inv (H_Inv hc0 hei) hsisr) hgR.1)
    (exp_Inv hpe.1 he.2.1)) (exp_Inv hpI.1 he.2.1)
  have hri' : hri.Invariant tr := hhri ▸
    hash_Inv (tuple_Inv (by simp) (by simp [hcii, (pub_publishable "id" tr).1, (gx_pub hR.1 hR.2.1).1, hpe.1]))
  have hr0' : hr0.Invariant tr := hhr0 ▸ hash_Inv (tuple_Inv (by simp) (by simp [hri', hast.1]))
  have hk6 : h(⟪cr5, psk, pub "3"⟫).Invariant tr :=
    hash_Inv (tuple_Inv (by simp) (by simp [hc5, hpsk.2.1, (pub_publishable "3" tr).1]))
  have hrt : h(⟪cr5, psk, pub "2"⟫).Invariant tr :=
    hash_Inv (tuple_Inv (by simp) (by simp [hc5, hpsk.2.1, (pub_publishable "2" tr).1]))
  have hr1 : h(⟪hr0, ats⟫).Invariant tr :=
    hash_Inv (tuple_Inv (by simp) (by simp [hr0', hats.1]))
  have hr2 : h(⟪h(⟪hr0, ats⟫), gx ekR⟫).Invariant tr :=
    hash_Inv (tuple_Inv (by simp) (by simp [hr1, hgR.1]))
  have hr3 : h(⟪h(⟪h(⟪hr0, ats⟫), gx ekR⟫),
      h(⟪cr5, psk, pub "2"⟫)⟫).Invariant tr :=
    hash_Inv (tuple_Inv (by simp) (by simp [hr2, hrt]))
  refine aead_pub hk6 (pub_publishable _ _).1 hr3 (.inl ⟨publishable_canFlow (pub_publishable _ _) _,
    fun x k p s' a had => ?_, fun pkR' pekI' pkI' s' kr1' ats' pekR' cr5' psk' had => ?_, fun had => (ad0_hash had).elim⟩)
  · simp only [List.cons.injEq, and_true] at had
    have h1 := (node_inj (had.symm.trans (eh _))).2
    simp only [List.cons.injEq, and_true] at h1
    have h2 := tuple_inj sig_known rfl (by simp) h1
    simp only [List.cons.injEq, and_true] at h2
    have := (node_inj (h2.2.trans (eh _))).1
    simp at this
  · simp only [List.cons.injEq, and_true] at had
    obtain ⟨hA, hB⟩ := h2_inj had
    obtain ⟨rfl, rfl, -⟩ := h3_inj hB
    obtain ⟨hA1, rfl⟩ := h2_inj hA
    obtain ⟨hr0e, -⟩ := h2_inj hA1
    rw [hhr0] at hr0e
    obtain ⟨hrie, haste⟩ := h2_inj hr0e
    rw [hhri] at hrie
    obtain ⟨-, -, rfl, rfl⟩ := h4_inj hrie
    rw [hast_eq] at haste
    obtain ⟨-, hm, -⟩ := aead3_inj haste
    have hm' := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true] at hm'
    obtain ⟨rfl, -⟩ := hm'
    exact ⟨j, hRK⟩

theorem resp_ok : RuleInvF Handshake_Resp
    (fun _ i => (if i = 0 then fun v => ekL (gx v) else fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hsi := hprems (Prem.persistent (LFact.user (Fact.F_StateInvariants σ.id σ.psk σ.ltkR σ.pkI σ.sisr)))
    (by simp [Handshake_Resp])
  simp only [Prem.fact, stateInv_user] at hsi
  have hsi : statOk σ.psk σ.ltkR σ.pkI σ.sisr tr ∧ idU σ.id σ.psk σ.ltkR σ.pkI tr := hsi
  have hin := hprems _ (List.getElem_mem (l := Handshake_Resp.prems σ fr) (n := 2) (by simp [Handshake_Resp]))
  simp only [Handshake_Resp, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact, stateInv_In] at hin
  have h0 := hfr 0 (by decide)
  have hf0 := hfresh 0 (by decide)
  have he : ephOk fr[0] tr := ⟨hf0.1, h0.1, h0.2.1⟩
  obtain ⟨⟨hpsk, hR, ltkB, hB, hP, hsisr⟩, hidu⟩ := hsi
  have hm1 := tuple_args_publishable sig_known rfl hin (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm1
  obtain ⟨-, -, -, -, hats, -, -⟩ := hm1
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Handshake_Resp, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨_, _, _, _, _, _, rfl, ltkB, σ.ltkR, fr[0], hB, hR, he, hpsk, hP, rfl, rfl, ?_⟩
      (try dsimp only [Handshake_Resp.aempt, Handshake_Resp.astat, Handshake_Resp.ats, Handshake_Resp.cr0, Handshake_Resp.cr1, Handshake_Resp.cr2, Handshake_Resp.cr3, Handshake_Resp.cr4, Handshake_Resp.cr5, Handshake_Resp.cr6, Handshake_Resp.cri, Handshake_Resp.eier, Handshake_Resp.eisr, Handshake_Resp.ekR, Handshake_Resp.hr0, Handshake_Resp.hr1, Handshake_Resp.hr2, Handshake_Resp.hr3, Handshake_Resp.hri, Handshake_Resp.hrt, Handshake_Resp.kr1, Handshake_Resp.kr2, Handshake_Resp.kr6, Handshake_Resp.m1, Handshake_Resp.m2, Handshake_Resp.pekR, Handshake_Resp.pkR, Handshake_Resp.sidR, Handshake_Resp.sier]; rw [hsisr]); rfl
    · intro pkI' pkR' pekI' pekR' psk' ck' hmem
      obtain ⟨a', ha', hae⟩ := List.mem_map.1 hmem
      simp only [LAction.user.injEq] at hae
      subst hae
      simp only [Handshake_Resp, List.mem_cons, List.not_mem_nil, or_false, Action.RKeys.injEq,
        reduceCtorEq] at ha'
      have ht := tuple_inj sig_known rfl (by simp) ha'
      simp only [List.cons.injEq, and_true] at ht
      obtain ⟨rfl, rfl, rfl, -, -, -⟩ := ht
      rcases aead_inv hats with ⟨-, hpr⟩ | ⟨-, hkp⟩
      · obtain ⟨pkR0, pekI0, hx, hpe0, hwf, hl⟩ := hpr.1 _ _ _ _ _ (by (try dsimp only [Handshake_Resp.aempt, Handshake_Resp.astat, Handshake_Resp.ats, Handshake_Resp.cr0, Handshake_Resp.cr1, Handshake_Resp.cr2, Handshake_Resp.cr3, Handshake_Resp.cr4, Handshake_Resp.cr5, Handshake_Resp.cr6, Handshake_Resp.cri, Handshake_Resp.eier, Handshake_Resp.eisr, Handshake_Resp.ekR, Handshake_Resp.hr0, Handshake_Resp.hr1, Handshake_Resp.hr2, Handshake_Resp.hr3, Handshake_Resp.hri, Handshake_Resp.hrt, Handshake_Resp.kr1, Handshake_Resp.kr2, Handshake_Resp.kr6, Handshake_Resp.m1, Handshake_Resp.m2, Handshake_Resp.pekR, Handshake_Resp.pkR, Handshake_Resp.sidR, Handshake_Resp.sier]; rw [eh, haead]))
        have h1 := (node_inj ((eh _).symm.trans (hx.trans (eh _)))).2
        simp only [List.cons.injEq, and_true] at h1
        have h2 := tuple_inj sig_known rfl (by simp) h1
        simp only [List.cons.injEq, and_true, true_and] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact .inl ⟨hwf, hl, hpe0⟩
      · have hc := htuple_corrupt (corrupt_of_canFlow hkp.2) σ.sisr (by simp)
        rw [hsisr, hP] at hc
        rcases dh_corrupt hR.1 hB.1 hc with h | h
        · rw [hR.2.2] at h; exact .inr (.inr h)
        · rw [hB.2.2] at h; exact .inr (.inl (by rw [hP]; exact h))
  have h1 := lift3 hle (hfr 1 (by decide))
  have he' := ephOk_later hle he
  have hR' := ltkOk_later hle hR
  have hB' := ltkOk_later hle hB
  have hpsk' := pskOk_later hle hpsk
  have hin' := Bytes.Publishable.mono_fast _ _ _ hle hin
  have hm1' := tuple_args_publishable sig_known rfl hin' (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm1'
  obtain ⟨-, hsidI', hpekI', hast', hats', -, -⟩ := hm1'
  have hpI : σ.pkI.Publishable tr' := hP ▸ gx_pub hB'.1 hB'.2.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Handshake_Resp, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · refine ⟨fun _ _ _ _ _ he => (pub_ne_pub_tuple he (by decide)).elim, fun sidR pekI pekR cr he => ?_⟩
      have ht := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true, true_and] at ht
      obtain ⟨-, rfl, rfl, rfl⟩ := ht
      refine ⟨σ.psk, σ.ltkR, σ.pkI, fr[0], idU_later hle hidu, he', rfl, ?_⟩
      dsimp only [chainR, Handshake_Resp.cr6, Handshake_Resp.cr5, Handshake_Resp.cr4, Handshake_Resp.cr3,
        Handshake_Resp.cr2, Handshake_Resp.cr1, Handshake_Resp.cr0, Handshake_Resp.cri, Handshake_Resp.eisr,
        Handshake_Resp.eier, Handshake_Resp.sier, Handshake_Resp.pekR, Handshake_Resp.ekR]
      rw [hsisr]; rfl
    · trivial
    · exact he'
  · intro o ho
    simp only [Handshake_Resp, List.mem_singleton] at ho
    subst ho
    have hp1 : fr[1].Publishable tr' := ⟨h1.1, by rw [h1.2.1]; exact Label.canFlow_refl _ _⟩
    have hRK := actionAt_of_loggedAt hlog (List.mem_cons_self (a := Action.RKeys _) (l := _))
    have hae := resp_msg_pub hpekI' hR' hpI (hsisr ▸ exp_Inv hpI.1 hR'.2.1) he' hpsk' hast' hats'
      rfl rfl rfl rfl rfl rfl hRK
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hsidI', hp1, gx_pub he'.1 he'.2.1, hae,
      isPub_publishable hwf.2.2.2.2.2.2.2.2.2.2.1 tr', isPub_publishable hwf.2.2.2.2.2.2.2.2.2.2.2 tr'⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, agentKeyGen_ok⟩
  · exact ⟨_, pskKeyGen_ok⟩
  · exact ⟨_, pskReveal_ok⟩
  · exact ⟨_, akReveal_ok⟩
  · exact ⟨_, ekReveal_ok⟩
  · exact ⟨_, addPk_ok⟩
  · exact ⟨_, init_ok⟩
  · exact ⟨_, resp_ok⟩
  · exact ⟨_, complete_ok⟩
  · exact ⟨_, confirm_ok⟩

/-! ## The lemmas -/

/-- A label of a key at a prefix, on the full trace. -/
theorem label_full {trP : ProofTrace} {i : Nat} {x : Bytes} {L : Label}
    (h : x.Invariant (trP.prefix i) ∧ x.label (trP.prefix i) = L) : x.label trP = L := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2

/-- **`key_secrecy`**: a key on which an initiator and a responder agree is secret unless the
    pre-shared key and a static and ephemeral key of one side were revealed. -/
theorem key_secrecy_proof : key_secrecy := by
  intro tr h _ _ pki pkr peki pekr psk ck i i2 ⟨hi, hi2⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨-, -, -, ⟨pkI, pkR, pekI, pekR, psk', ck', ht, ⟨e, he, hpe⟩, -⟩⟩ := act_inv hinv hi
  obtain ⟨-, -, -, ⟨pkI2, pkR2, pekI2, pekR2, psk2, ck2, ht2, ltkI, ltkR, ekR, hI, hR, hE, hP, hpkI, hpkR, hpekR, hck⟩⟩ :=
    act_inv hinv hi2
  have h1 := tuple_inj sig_known rfl (by simp) ht
  have h2 := tuple_inj sig_known rfl (by simp) ht2
  simp only [List.cons.injEq, and_true] at h1 h2
  obtain ⟨-, -, rfl, -, -, -⟩ := h1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h2
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K ck : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hcj, hcc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hcj), hck] at hcc
    obtain ⟨hc5, hpk⟩ := H_corrupt hcc
    obtain ⟨hc4, hsier⟩ := H_corrupt hc5
    obtain ⟨hc3, heier⟩ := H_corrupt hc4
    obtain ⟨hc2, -⟩ := H_corrupt hc3
    obtain ⟨hc1, hsisr⟩ := H_corrupt hc2
    obtain ⟨-, heisr⟩ := H_corrupt hc1
    rw [hpkI] at hsier hsisr
    rw [hpe] at heier heisr
    have lI := label_full hI.2
    have lR := label_full hR.2
    have lE := label_full hE.2
    have le := label_full he.2
    rw [label_full hP.2] at hpk
    have cI : (ltkI.label trP).IsCorrupt trP.erase → ∃ j, ActionAt trP.erase j (LAction.user (Action.Reveal_AK pki)) :=
      fun h => by rw [lI, ← hpkI] at h; exact h
    have cR : (ltkR.label trP).IsCorrupt trP.erase → ∃ j, ActionAt trP.erase j (LAction.user (Action.Reveal_AK pkr)) :=
      fun h => by rw [lR, ← hpkR] at h; exact h
    have cE : (ekR.label trP).IsCorrupt trP.erase → ∃ j, ActionAt trP.erase j (LAction.user (Action.Reveal_EphK pekr)) :=
      fun h => by rw [lE, ← hpekR] at h; exact h
    have ce : (e.label trP).IsCorrupt trP.erase → ∃ j, ActionAt trP.erase j (LAction.user (Action.Reveal_EphK peki)) :=
      fun h => by rw [le, ← hpe] at h; exact h
    refine ⟨hpk, ?_⟩
    rcases dh_corrupt hE.1 hI.1 hsier with s1 | s1 <;>
    rcases dh_corrupt hE.1 he.1 heier with s2 | s2 <;>
    rcases dh_corrupt hR.1 hI.1 hsisr with s3 | s3 <;>
    rcases dh_corrupt hR.1 he.1 heisr with s4 | s4
    all_goals first
      | exact .inr (let ⟨a, ha⟩ := cR ‹_›; let ⟨b, hb⟩ := cE ‹_›; ⟨a, b, ha, hb⟩)
      | exact .inl (let ⟨a, ha⟩ := cI ‹_›; let ⟨b, hb⟩ := ce ‹_›; ⟨a, b, ha, hb⟩)
  · exact .inl hK

/-- **`identity_hiding`**: the adversary learns a responder's identity surrogate only if the
    responder's or the initiator's static key, or the initiator's ephemeral, was revealed. -/
theorem identity_hiding_proof : identity_hiding := by
  intro tr h _ _ pki pkr peki pekr ck sur i j ⟨hi, hs, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem, ⟨pkI, pkR, pekI, pekR, psk, ck', ht, -⟩⟩ := act_inv hinv hi
  obtain ⟨ri', hri', -, hS⟩ := act_inv hinv hs
  obtain rfl := logged_unique hri hri'
  have ht' := ht
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl, tuple_cons sig_known rfl, tuple_cons sig_known rfl,
    tuple_cons sig_known rfl, tuple_cons sig_known rfl, tuple_cons sig_known rfl, tuple_cons sig_known rfl] at ht'
  have e1 := (node_inj ht').2
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨rfl, e1⟩ := e1
  have e2 := (node_inj e1).2
  simp only [List.cons.injEq, and_true] at e2
  obtain ⟨rfl, e2⟩ := e2
  have e3 := (node_inj e2).2
  simp only [List.cons.injEq, and_true] at e3
  obtain ⟨rfl, -⟩ := e3
  rw [ht] at hmem
  rcases hS _ _ _ _ _ _ hmem with ⟨hwf, hl, hpe⟩ | hc | hc
  · obtain ⟨hsj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hsj), ← label_trP hwf, hl] at hcj
    rcases hcj with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact .inl ⟨k, hk⟩
    · exact .inr (.inr ⟨k, by rw [hpe]; exact hk⟩)
  · obtain ⟨k, hk⟩ := hc
    rw [Trace.erase_prefix] at hk
    exact .inr (.inl ⟨k, (actionAt_prefix hk).2⟩)
  · obtain ⟨k, hk⟩ := hc
    rw [Trace.erase_prefix] at hk
    exact .inl ⟨k, (actionAt_prefix hk).2⟩

/-- **`I_disagreement_implies_Sr_or_SiEi_compromise_and_PSK_compromise`**: an initiator that completed
    a handshake without a matching responder session saw a publishable key `ki6`, so the pre-shared
    key, and the responder's static key or the initiator's static and ephemeral keys, were revealed
    before. -/
theorem I_disagreement_implies_Sr_or_SiEi_compromise_and_PSK_compromise_proof :
    I_disagreement_implies_Sr_or_SiEi_compromise_and_PSK_compromise := by
  intro tr h _ _ pki pkr peki pekr psk ck i ⟨hi, hno⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨-, -, -, ⟨pkI, pkR, pekI, pekR, psk', ck', ht, -, hcase⟩⟩ := act_inv hinv hi
  have h1 := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
  have early : ∀ {a : Action}, (∃ j, ActionAt (trP.prefix i).erase j (LAction.user a)) →
      ∃ j, ActionAt trP.erase j (LAction.user a) ∧ j < i := by
    rintro a ⟨j, hj⟩
    rw [Trace.erase_prefix] at hj
    exact ⟨j, (actionAt_prefix hj).2, (actionAt_prefix hj).1⟩
  rcases hcase with hr | ⟨hp, hR | ⟨hI, hE⟩⟩
  · obtain ⟨j, hj, hji⟩ := early hr
    exact (hno ⟨j, hji, hj⟩).elim
  · exact ⟨early hp, .inl (early hR)⟩
  · obtain ⟨j, hj, hji⟩ := early hI
    obtain ⟨j2, hj2, hj2i⟩ := early hE
    exact ⟨early hp, .inr ⟨j, j2, hj, hji, hj2, hj2i⟩⟩

/-- **`R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise`**: a responder whose check
    `verify_u(data, '0', cr) = true` succeeded (`Eq_testing`) received `aead(cr, p, '0')`. An honest
    one comes from an initiator's `IKeys` with the chaining key `cr`; equal chaining keys have equal
    components, so that `IKeys` matches the responder's `RConfirm`. Otherwise `cr` is publishable,
    which needs the pre-shared key, and the initiator's static key or the responder's static key and
    ephemeral, revealed before. -/
theorem R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise_proof :
    R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise := by
  intro tr h _ hres pki pkr peki pekr psk ck i ⟨hi, hno⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hC⟩ := act_inv hinv hi
  obtain ⟨pkI, pkR, pekI, pekR, psk', ck', ht, hcase⟩ := hC (fun x y hm => hres.1 x y i ⟨ri, hri, hm⟩)
  have h1 := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
  have early : ∀ {a : Action}, (∃ j, ActionAt (trP.prefix i).erase j (LAction.user a)) →
      ∃ j, ActionAt trP.erase j (LAction.user a) ∧ j < i := by
    rintro a ⟨j, hj⟩
    rw [Trace.erase_prefix] at hj
    exact ⟨j, (actionAt_prefix hj).2, (actionAt_prefix hj).1⟩
  rcases hcase with hr | ⟨hp, hI | ⟨hR, hE⟩⟩
  · obtain ⟨j, hj, hji⟩ := early hr
    exact (hno ⟨j, hji, hj⟩).elim
  · exact ⟨early hp, .inl (early hI)⟩
  · obtain ⟨j, hj, hji⟩ := early hR
    obtain ⟨j2, hj2, hj2i⟩ := early hE
    exact ⟨early hp, .inr ⟨j, j2, hj, hj2, hj2i, hji⟩⟩

end WireGuard
