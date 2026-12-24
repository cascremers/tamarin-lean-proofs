/-
  Design document §16 (D70, D81): the lemmas `secret_k_asme`, `secret_k_amf`, `secret_k_enb` and
  `secret_k_gnb_star` of
  `examples/wisec21-5G-handover/inter-5G/EPS_to_5GS_over_N26/5G_handover.spthy`, proven with Bob
  DyLean's methodology, without hypotheses.

  The labels:
  * a UE's `K_ASME` is corrupt once its MME's secure channels are compromised
    (`Rev(MME, 'secureChannel')`), or it is revealed to its MME (`Rev(MME, <'K_ASME', K>)`); its usage
    names the UE's SUPI and eNB;
  * a key derivation `KDF(args)` (role `kdf`) is corrupt once `Rev(_, <_, KDF(args)>)` is logged;
    the handover's `K_gNB = KDF(KDF(_, _), 'MAX_NAS_COUNT')`, which the AMF sends to a gNB, also once
    the channels of the AMF of its stored `!Handover_Session` are compromised (`hoSession`, D81: the
    AMF step's obligation knows where its premises are stored, `RuleInvP`).
  A message in a secure channel from `A` is publishable once `A`'s channels are compromised. The
  AMF's `K_ASME` and `NH` are the MME's (its `!Handover_Session` fact). At the end, a known key's
  label is corrupt: a compromise of the MME's channels, a reveal of `K_ASME` to the MME, or a reveal
  of the derived key itself, by the parties its usage names (the reveals of other derived keys reveal
  other terms). `secret_k_gnb_star`: a stored handover session of a `K_gNB` is unique (the MME step
  that stores it consumes the `St_1_MME` of a fresh `K_ASME`, and the trace is linear: `hs_unique`),
  so its AMF is the handover's.
-/
import Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvP
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace eps_to_5gs_over_n26_handover

#tamarin_proof_traces roles [("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

abbrev KDF (a b : Bytes) : Bytes := KDF(a, b)
abbrev MAX : Bytes := pub "MAX_NAS_COUNT"
/-- The `NH` of a UE's initialisation. -/
abbrev nh0 (K : Bytes) : Bytes := KDF K (KDF K (KDF K MAX))

/-- `X`'s secure channels were compromised. -/
def scRev (tr : ExecTrace) (X : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Rev X (pub "secureChannel")))

theorem scRev_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {X : Bytes} (h : scRev tr1 X) : scRev tr2 X :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- The label of a UE's `K_ASME`: corrupt once its MME's channels are compromised, or it is revealed. -/
def asmeLabel (M K : Bytes) : Label where
  IsCorrupt tr := scRev tr M ∨ ∃ j, ActionAt tr j (LAction.user (Action.Rev M ⟪pub "K_ASME", K⟫))
  isCorrupt_mono _ _ hle := fun h => h.imp (scRev_later hle) (fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩)

/-- The usage of a UE's `K_ASME`: its SUPI and eNB. -/
def asmeUsage (S e : Bytes) : Usage := { type := "HoAsme", tag := "", data := some (node "pair" [S, e]) }

theorem asmeUsage_inj {S e S' e' : Bytes} (h : asmeUsage S e = asmeUsage S' e') : S = S' ∧ e = e' := by
  simp only [asmeUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  simpa using (node_inj h).2

/-- The handover's `K_gNB`. -/
def kdfWeak (args : List Bytes) : Prop := ∃ c d, args = [KDF(c, d), MAX]

/-- `K` is the `NH` of a stored handover session whose AMF is `A` (D81: a fact that no event
    names; the AMF sends this `K_gNB` to the gNB over its N2 channel). -/
def hoSession (tr : ExecTrace) (K A : Bytes) : Prop :=
  ∃ i M g e S, (tr.at? i : Option (StE Fact)) = some ⟨LFact.user (Fact.Handover_Session K ⟪A, M, g, e, S⟫)⟩

theorem hoSession_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {K A : Bytes} (h : hoSession tr1 K A) :
    hoSession tr2 K A := by
  obtain ⟨i, M, g, e, S, hi⟩ := h
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, M, g, e, S, this⟩

/-- The label of a key derivation: corrupt once revealed, and the handover's `K_gNB` also once the
    channels of the AMF of its handover session are compromised. -/
def kdfLabelH (args : List Bytes) : Label where
  IsCorrupt tr := (∃ j X t, ActionAt tr j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) ∨
    (kdfWeak args ∧ ∃ A, hoSession tr (app sig "KDF" args) A ∧ scRev tr A)
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (fun ⟨j, X, t, h⟩ => ⟨j, X, t, actionAt_later hle h⟩)
      (fun ⟨hw, A, hA, h⟩ => ⟨hw, A, hoSession_later hle hA, scRev_later hle h⟩)

/-- A `ho_cmd` under `Ke` was forwarded by an eNB step: its stored `St_2_eNB` holds `Ke`, and its stored
    `RcvS` holds the MME's `ho_cmd` (D81). -/
def enbFwd (tr : ExecTrace) (Ke g : Bytes) : Prop :=
  ∃ i e M s, (tr.at? i : Option (StE Fact)) = some ⟨LFact.user (Fact.St_2_eNB e Ke M s g)⟩ ∧
    ∃ i' cid, (tr.at? i' : Option (StE Fact)) = some ⟨LFact.user (Fact.RcvS cid M e ⟪pub "ho_cmd", s⟫)⟩

theorem enbFwd_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {Ke g : Bytes} (h : enbFwd tr1 Ke g) :
    enbFwd tr2 Ke g := by
  obtain ⟨i, e, M, s, hi, i', cid, hi'⟩ := h
  have h1 := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  have h2 := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i' hle
  rw [hi] at h1
  rw [hi'] at h2
  exact ⟨i, e, M, s, h1, i', cid, h2⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  encPredK k _ m tr := (∀ K, k = KDF K MAX → ∀ g, m = ⟪pub "ho_cmd", g⟫ → enbFwd tr.erase k g) ∧
    (m = ⟪pub "handover_complete"⟫ → ∃ S g j, ActionAt tr.erase j
      (LAction.user (Action.Running S g ⟪pub "gNB", pub "UE", ⟪pub "K_gNB_star", k⟫⟫)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := kdfLabelH args

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    refine ⟨fun K hK g hm => enbFwd_later (Trace.erase.mono _ _ hle) (h.1 K hK g hm), fun hm => ?_⟩
    obtain ⟨S, g, j, hj⟩ := h.2 hm
    exact ⟨S, g, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩)
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The parts of channel messages that receivers forward. -/
def pubParts (m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ K s g nas NH ncc, m = ⟪pub "fr_req", K, s, g, nas, NH, ncc⟫ → s.Publishable tr) ∧
  (∀ a NH c, m = ⟪pub "ho_req", a, NH, c⟫ → a.Publishable tr) ∧
  (∀ s g, m = ⟪pub "ho_required", s, g⟫ → g.Publishable tr)

/-- A message in a secure channel from `A`: publishable once `A`'s channels are compromised. -/
def chanInv (cid A m : Bytes) (tr : ProofTrace) : Prop :=
  cid.Publishable tr ∧ m.Invariant tr ∧ pubParts m tr ∧
    ∀ tr', tr ≤ tr' → scRev tr'.erase A → m.Publishable tr'

/-- A UE's `K_ASME`: fresh, labelled by its MME. -/
def asmeOk (K M : Bytes) (tr : ProofTrace) : Prop :=
  isFresh K = true ∧ K.Invariant tr ∧ K.label tr = asmeLabel M K

theorem asmeOk_later {K M : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : asmeOk K M tr1) : asmeOk K M tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono K tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

/-- The AMF step that derived `K_AMF = Kamf` from `K_ASME = K` and the handover's `K_gNB`. -/
def kdEv (tr : ExecTrace) (K Kamf : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.KeyDerived ⟪pub "K_AMF", Kamf⟫ K)) ∧
    ActionAt tr j (LAction.user (Action.KeyDerived ⟪pub "NH", KDF Kamf MAX⟫ Kamf))

theorem kdEv_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {K Kamf : Bytes} (h : kdEv tr1 K Kamf) : kdEv tr2 K Kamf :=
  let ⟨j, h1, h2⟩ := h; ⟨j, actionAt_later hle h1, actionAt_later hle h2⟩

/-- An AMF's handover keys: `K_AMF` of `K_ASME`, the stored session of its `K_gNB`, and its step. -/
def amfSt (A K Kamf : Bytes) (tr : ProofTrace) : Prop :=
  Kamf = KDF K (nh0 K) ∧ hoSession tr.erase (KDF Kamf MAX) A ∧ kdEv tr.erase K Kamf

theorem amfSt_later {A K Kamf : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : amfSt A K Kamf tr1) :
    amfSt A K Kamf tr2 :=
  ⟨h.1, hoSession_later (Trace.erase.mono _ _ hle) h.2.1, kdEv_later (Trace.erase.mono _ _ hle) h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS cid A _ m => chanInv cid A m tr
    | .Sec cid A _ m => chanInv cid A m tr
    | .RcvS cid A _ m => chanInv cid A m tr
    | .AMF x => x.Publishable tr
    | .MME x => x.Publishable tr
    | .ENB x => x.Publishable tr
    | .GNB x => x.Publishable tr
    | .UE x => x.Publishable tr
    | .N26 cid _ _ => cid.Publishable tr
    | .N2 cid _ _ => cid.Publishable tr
    | .S1 cid _ _ => cid.Publishable tr
    | .Ltk_sym_asme _ M _ d => ∃ K, d = ⟪pub "K_ASME", K⟫ ∧ asmeOk K M tr
    | .Ltk_sym_amf _ S d => ∃ K, d = ⟪pub "K_AMF", KDF K (nh0 K)⟫ ∧ isFresh K = true ∧
        K.Invariant tr ∧ ∃ e, K.HasUsage (asmeUsage S e) tr
    | .Intermediate_key A _ _ d => ∃ K, isFresh K = true ∧ K.Invariant tr ∧
        (d = ⟪pub "NH", nh0 K⟫ ∨
          (d = ⟪pub "NH", KDF (KDF K (nh0 K)) MAX⟫ ∧ hoSession tr.erase (KDF (KDF K (nh0 K)) MAX) A))
    | .Session_key S e d =>
        (∃ K, d = ⟪pub "K_eNB", KDF K MAX⟫ ∧ isFresh K = true ∧ K.Invariant tr ∧
          K.HasUsage (asmeUsage S e) tr) ∨
        (∃ NH, d = ⟪pub "K_gNB_star", KDF NH e⟫ ∧ NH.Invariant tr ∧ e.Invariant tr ∧ isFresh e = true)
    | .St_1_UE S K _ NH M g e => asmeOk K M tr ∧ K.HasUsage (asmeUsage S e) tr ∧ NH = nh0 K ∧ g.Invariant tr
    | .St_1_eNB e Ke M s g => (∃ K S, Ke = KDF K MAX ∧ asmeOk K M tr ∧ K.HasUsage (asmeUsage S e) tr) ∧
        s.Publishable tr ∧ g.Publishable tr
    | .St_2_eNB e Ke M s g => (∃ K S, Ke = KDF K MAX ∧ asmeOk K M tr ∧ K.HasUsage (asmeUsage S e) tr) ∧
        s.Publishable tr ∧ g.Publishable tr
    | .St_3_eNB e Ke M _ _ => ∃ K S, Ke = KDF K MAX ∧ asmeOk K M tr ∧ K.HasUsage (asmeUsage S e) tr
    | .St_1_MME M K nas S NH ncc s => asmeOk K M tr ∧ (∃ e, K.HasUsage (asmeUsage S e) tr) ∧ NH = nh0 K ∧
        nas = pub "0" ∧ ncc = pub "0" ∧ s.Publishable tr
    | .St_2_MME M K _ NH _ _ _ _ _ s => asmeOk K M tr ∧ NH = nh0 K ∧ s.Publishable tr
    | .Handover_Session NHs tup => ∃ K A M g e S, NHs = KDF (KDF K (nh0 K)) MAX ∧ tup = ⟪A, M, g, e, S⟫ ∧
        isFresh K = true ∧ K.Invariant tr ∧ ∃ e', K.HasUsage (asmeUsage S e') tr
    | .St_1_AMF A K Kamf _ _ s _ _ => s.Publishable tr ∧ amfSt A K Kamf tr
    | .St_2_AMF A K Kamf _ _ _ _ _ => amfSt A K Kamf tr
    | .St_3_AMF A K Kamf => amfSt A K Kamf tr
    | .St_1_gNB g Ks _ _ _ _ => (∃ NH, Ks = KDF NH g) ∧ isFresh g = true
    | .St_2_gNB g Ks => (∃ NH, Ks = KDF NH g) ∧ isFresh g = true
    | .St_2_UE S K Kamf Ks M g e => asmeOk K M tr ∧ K.HasUsage (asmeUsage S e) tr ∧ Kamf = KDF K (nh0 K) ∧
        Ks = KDF (KDF Kamf MAX) g ∧ isFresh g = true
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have hch : ∀ {cid A m : Bytes}, chanInv cid A m tr1 → chanInv cid A m tr2 := by
      intro cid A m ⟨hc, hm, ⟨p1, p2, p3⟩, hr⟩
      refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hc, Bytes.Invariant.mono_fast _ _ _ hle hm,
        ⟨fun K s g nas NH ncc he => Bytes.Publishable.mono_fast _ _ _ hle (p1 K s g nas NH ncc he),
         fun a NH c he => Bytes.Publishable.mono_fast _ _ _ hle (p2 a NH c he),
         fun s g he => Bytes.Publishable.mono_fast _ _ _ hle (p3 s g he)⟩,
        fun tr' h2 hs => hr tr' (Trace.le_trans _ _ _ hle h2) hs⟩
    have hp : ∀ {x : Bytes}, x.Publishable tr1 → x.Publishable tr2 := fun h => Bytes.Publishable.mono_fast _ _ _ hle h
    have hi : ∀ {x : Bytes}, x.Invariant tr1 → x.Invariant tr2 := fun h => Bytes.Invariant.mono_fast _ _ _ hle h
    have hu : ∀ {x : Bytes} {u : Usage}, x.Invariant tr1 → x.HasUsage u tr1 → x.HasUsage u tr2 :=
      fun hx h => Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hx) hle h
    cases f with
    | SndS cid A B m => exact hch h
    | Sec cid A B m => exact hch h
    | RcvS cid A B m => exact hch h
    | AMF x => exact hp h
    | MME x => exact hp h
    | ENB x => exact hp h
    | GNB x => exact hp h
    | UE x => exact hp h
    | N26 cid a b => exact hp h
    | N2 cid a b => exact hp h
    | S1 cid a b => exact hp h
    | Ltk_sym_asme A M S d => obtain ⟨K, hd, hk⟩ := h; exact ⟨K, hd, asmeOk_later hle hk⟩
    | Ltk_sym_amf A S d =>
      obtain ⟨K, hd, hf, hk, e, hku⟩ := h; exact ⟨K, hd, hf, hi hk, e, hu hk hku⟩
    | Intermediate_key A M g d =>
      obtain ⟨K, hf, hk, hd⟩ := h
      exact ⟨K, hf, hi hk, hd.imp id (fun h => ⟨h.1, hoSession_later (Trace.erase.mono _ _ hle) h.2⟩)⟩
    | Session_key S e d =>
      rcases h with ⟨K, hd, hf, hk, hku⟩ | ⟨NH, hd, hn, hei, he⟩
      · exact .inl ⟨K, hd, hf, hi hk, hu hk hku⟩
      · exact .inr ⟨NH, hd, hi hn, hi hei, he⟩
    | St_1_UE S K Ke NH M g e =>
      obtain ⟨hk, hku, hn, hg⟩ := h; exact ⟨asmeOk_later hle hk, hu hk.2.1 hku, hn, hi hg⟩
    | St_1_eNB e Ke M s g =>
      obtain ⟨⟨K, S, hke, hk, hku⟩, hs, hg⟩ := h
      exact ⟨⟨K, S, hke, asmeOk_later hle hk, hu hk.2.1 hku⟩, hp hs, hp hg⟩
    | St_2_eNB e Ke M s g =>
      obtain ⟨⟨K, S, hke, hk, hku⟩, hs, hg⟩ := h
      exact ⟨⟨K, S, hke, asmeOk_later hle hk, hu hk.2.1 hku⟩, hp hs, hp hg⟩
    | St_3_eNB e Ke M s g =>
      obtain ⟨K, S, hke, hk, hku⟩ := h
      exact ⟨K, S, hke, asmeOk_later hle hk, hu hk.2.1 hku⟩
    | St_1_MME M K nas S NH ncc s =>
      obtain ⟨hk, ⟨e, hku⟩, hn, hnas, hncc, hs⟩ := h
      exact ⟨asmeOk_later hle hk, ⟨e, hu hk.2.1 hku⟩, hn, hnas, hncc, hp hs⟩
    | St_2_MME M K nas NH ncc A g e S s =>
      obtain ⟨hk, hn, hs⟩ := h; exact ⟨asmeOk_later hle hk, hn, hp hs⟩
    | Handover_Session NHs tup =>
      obtain ⟨K, A, M, g, e, S, hn, ht, hf, hk, e', hku⟩ := h
      exact ⟨K, A, M, g, e, S, hn, ht, hf, hi hk, e', hu hk hku⟩
    | St_1_AMF A K Kamf NHn NCCn s g id => exact ⟨hp h.1, amfSt_later hle h.2⟩
    | St_2_UE S K Kamf Ks M g e =>
      obtain ⟨hk, hku, hka, hks, hg⟩ := h; exact ⟨asmeOk_later hle hk, hu hk.2.1 hku, hka, hks, hg⟩
    | St_1_gNB _ _ _ _ _ _ => exact h
    | St_2_AMF A K Kamf _ _ _ _ _ => exact amfSt_later hle h
    | St_3_MME _ _ _ _ => trivial
    | St_2_gNB _ _ => exact h
    | St_3_AMF A K Kamf => exact amfSt_later hle h

/-- What a reveal reveals. -/
def revInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ K, d = ⟪pub "K_ASME", K⟫ → isFresh K = true) ∧
  (∀ x, d = ⟪pub "K_AMF", x⟫ → ∃ S K, LAction.user (Action.Rev S d) ∈ acts ∧ x = KDF K (nh0 K) ∧
    isFresh K = true ∧ K.Invariant tr ∧ ∃ e, K.HasUsage (asmeUsage S e) tr) ∧
  (∀ x, d = ⟪pub "K_eNB", x⟫ → ∃ S e K, LAction.user (Action.Rev S d) ∈ acts ∧
    LAction.user (Action.Rev e d) ∈ acts ∧ x = KDF K MAX ∧ isFresh K = true ∧ K.Invariant tr ∧
    K.HasUsage (asmeUsage S e) tr) ∧
  (∀ x, d = ⟪pub "NH", x⟫ → ∃ K, isFresh K = true ∧ (x = nh0 K ∨
    (x = KDF (KDF K (nh0 K)) MAX ∧ ∃ A, LAction.user (Action.Rev A d) ∈ acts ∧ hoSession tr.erase x A))) ∧
  (∀ x, d = ⟪pub "K_gNB_star", x⟫ → ∃ NH g, x = KDF NH g ∧ isFresh g = true ∧
    LAction.user (Action.Rev g d) ∈ acts) ∧
  (∀ t x, d = ⟪t, x⟫ → t = pub "K_ASME" ∨ t = pub "K_AMF" ∨ t = pub "K_eNB" ∨ t = pub "NH" ∨
    t = pub "K_gNB_star")

/-- A handover's secrets: their labels and usages, with its honest parties. -/
def secInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ K, d = ⟪pub "K_ASME", K⟫ → ∃ M, asmeOk K M tr ∧ LAction.user (Action.Honest M) ∈ acts) ∧
  (∀ p, d = ⟪pub "K_AMF", p⟫ → ∃ K M S e, p = KDF K (nh0 K) ∧ asmeOk K M tr ∧
    K.HasUsage (asmeUsage S e) tr ∧ LAction.user (Action.Honest M) ∈ acts ∧ LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ r, d = ⟪pub "K_eNB", r⟫ → ∃ K M S e, r = KDF K MAX ∧ asmeOk K M tr ∧
    K.HasUsage (asmeUsage S e) tr ∧ LAction.user (Action.Honest M) ∈ acts ∧ LAction.user (Action.Honest e) ∈ acts) ∧
  (∀ s, d = ⟪pub "K_gNB_star", s⟫ → ∃ K M S e g A, s = KDF (KDF (KDF K (nh0 K)) MAX) g ∧ isFresh g = true ∧
    asmeOk K M tr ∧ K.HasUsage (asmeUsage S e) tr ∧ amfSt A K (KDF K (nh0 K)) tr ∧
    LAction.user (Action.Honest M) ∈ acts ∧ LAction.user (Action.Honest S) ∈ acts ∧
    LAction.user (Action.Honest g) ∈ acts ∧ LAction.user (Action.Honest A) ∈ acts)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev _ d => revInv d acts tr
    | .KeyDerived d q => (∀ t x, d = ⟪t, x⟫ → (t = pub "K_AMF" ∨ t = pub "K_eNB") → ∃ y, x = KDF q y) ∧
        ∀ x, d = ⟪pub "K_gNB_star", x⟫ → ∃ y, x = KDF q y
    | .Secret d => secInv d acts tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Terms -/

theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl

theorem kdf_Inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (KDF a b).Invariant tr := by
  show KDF(a, b).Invariant tr
  rw [ek]; exact (node_Invariant_kdf kdf_role (by decide) _ _).2 (by simp [ha, hb])

theorem kdf_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (KDF a b).Publishable tr :=
  app_publishable sig_known _ _ (by simp [ha, hb])

theorem kdf_inj {a b c d : Bytes} (h : KDF a b = KDF c d) : a = c ∧ b = d := by
  simp only [KDF, ek] at h; simpa using (node_inj h).2

theorem kdf_not_fresh {a b : Bytes} : isFresh (KDF a b) = false := by
  simp only [KDF, ek]; simp [isFresh, bytes_disjoint.rnd_node]

theorem pub_not_fresh {s : String} : isFresh (pub s) = false := by
  simp [isFresh, pub, bytes_disjoint.rnd_lit]

theorem kdf_ne_pub {a b : Bytes} {s : String} : KDF a b ≠ pub s := by
  simp only [KDF, ek]; intro e
  have h := isPub_pub s
  rw [← e] at h
  simp [isPub, bytes_disjoint.lit_node] at h

theorem fresh_ne_kdf {x a b : Bytes} (h : isFresh x = true) : x ≠ KDF a b := by
  intro e; rw [e, kdf_not_fresh] at h; exact Bool.false_ne_true h

theorem pair_inj' {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem pair_ne_pub {a b : Bytes} {s : String} : ⟪a, b⟫ ≠ pub s := by
  rw [tuple_cons sig_known rfl]; intro e
  have h := isPub_pub s
  rw [← e] at h
  simp [isPub, bytes_disjoint.lit_node] at h

/-- Tuples with different tags differ. -/
theorem tag_ne {a b : String} {x y : Bytes} {r r' : List Bytes} (hne : a ≠ b)
    (h : tuple sig (pub a :: x :: r) = tuple sig (pub b :: y :: r')) : False :=
  pub_ne hne (tuple_head h)

theorem nh0_Inv {K : Bytes} {tr : ProofTrace} (hk : K.Invariant tr) : (nh0 K).Invariant tr :=
  kdf_Inv hk (kdf_Inv hk (kdf_Inv hk (pub_publishable _ _).1))

theorem nh0_pub {K : Bytes} {tr : ProofTrace} (hk : K.Publishable tr) : (nh0 K).Publishable tr :=
  kdf_pub hk (kdf_pub hk (kdf_pub hk (pub_publishable _ _)))

/-- A key derivation is publishable once revealed. -/
theorem kdf_rev_pub {args : List Bytes} {tr : ProofTrace} (hi : (app sig "KDF" args).Invariant tr)
    (h : ∃ j X t, ActionAt tr.erase j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) :
    (app sig "KDF" args).Publishable tr := by
  refine ⟨hi, ?_⟩
  rw [ek args, node_label_kdf kdf_role (by decide)]
  intro T hT _
  obtain ⟨j, X, t, hj⟩ := h
  simp only [Label.isCorrupt_join]
  exact .inl (.inl ⟨j, X, t, actionAt_later hT hj⟩)

/-- The handover's `K_gNB` is publishable once the channels of its session's AMF are compromised. -/
theorem kgnb_pub {c d : Bytes} {tr : ProofTrace} (hi : (KDF (KDF c d) MAX).Invariant tr) {A : Bytes}
    (hA : hoSession tr.erase (KDF (KDF c d) MAX) A) (h : scRev tr.erase A) : (KDF (KDF c d) MAX).Publishable tr := by
  refine ⟨hi, ?_⟩
  show (KDF(KDF(c, d), MAX).label tr).CanFlow Label.pub tr.erase
  rw [ek [KDF(c, d), MAX], node_label_kdf kdf_role (by decide)]
  intro T hT _
  simp only [Label.isCorrupt_join]
  exact .inl (.inr ⟨⟨c, d, rfl⟩, A, hoSession_later hT hA, scRev_later hT h⟩)

/-- A `K_ASME` is publishable once its label is corrupt. -/
theorem asme_pub {K M : Bytes} {tr : ProofTrace} (hk : asmeOk K M tr) (hc : (asmeLabel M K).IsCorrupt tr.erase) :
    K.Publishable tr :=
  ⟨hk.2.1, by rw [hk.2.2]; intro T hT _; exact (asmeLabel M K).isCorrupt_mono _ _ hT hc⟩

theorem fresh_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage Usage.nothing tr) :
    x.Publishable tr := ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

/-- A publishable message in a secure channel. -/
theorem chan_pub {cid A m : Bytes} {tr : ProofTrace} (hc : cid.Publishable tr) (hm : m.Publishable tr) :
    chanInv cid A m tr := by
  refine ⟨hc, hm.1, ⟨?_, ?_, ?_⟩, fun tr' hle _ => Bytes.Publishable.mono_fast _ _ _ hle hm⟩
  · intro K s g nas NH ncc he; subst he; exact tuple_args_publishable sig_known rfl hm (by simp) s (by simp)
  · intro a NH c he; subst he; exact tuple_args_publishable sig_known rfl hm (by simp) a (by simp)
  · intro s g he; subst he; exact tuple_args_publishable sig_known rfl hm (by simp) g (by simp)

/-- A channel compromise reveals nothing that `revInv` speaks about. -/
theorem revInv_sc {acts : List (LAction Action)} {tr : ProofTrace} : revInv (pub "secureChannel") acts tr :=
  ⟨fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim, fun _ _ h => (pair_ne_pub h.symm).elim⟩

/-! ## The rules keep the invariant -/

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

theorem send_ok : RuleInvF send_secure (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.cid σ.A σ.B σ.m))) (by simp [send_secure])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
  intro c hc
  simp only [send_secure, List.mem_singleton] at hc
  subst hc
  exact FactInv.inv_later (Fact.Sec σ.cid σ.A σ.B σ.m) _ _ hle h1⟩

theorem receive_ok : RuleInvF receive_secure (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [receive_secure])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
  intro c hc
  simp only [receive_secure, List.mem_singleton] at hc
  subst hc
  exact FactInv.inv_later (Fact.RcvS σ.cid σ.A σ.B σ.m) _ _ hle h1⟩

theorem cin_ok : RuleInvF secureChannel_compromised_in (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.cid, σ.A, σ.B, σ.x⟫)) (by simp [secureChannel_compromised_in])
  simp only [Prem.fact, stateInv_In] at h1
  have hp := tuple_args_publishable sig_known rfl h1 (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [secureChannel_compromised_in]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_in, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact revInv_sc
    · exact revInv_sc
    · trivial
  · intro c hc
    simp only [secureChannel_compromised_in, List.mem_singleton] at hc
    subst hc
    exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle (hp _ (by simp)))
      (Bytes.Publishable.mono_fast _ _ _ hle (hp _ (by simp)))⟩

theorem cout_ok : RuleInvF secureChannel_compromised_out (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : chanInv σ.cid σ.A σ.m tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact revInv_sc
    · exact revInv_sc
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho
    subst ho
    have hsc : scRev tr'.erase σ.A := ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_out])⟩
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h1.1, h1.2.2.2 tr' hle hsc⟩)⟩

theorem initId_ok {r : Rule Fact Action} (hn : r.nFresh = 1)
    (hc : ∀ σ fr, ∀ c ∈ r.concs σ fr, ∀ tr, (fr[0]'(by omega)).Publishable tr → FactInv.inv c tr)
    (ho : ∀ σ fr, ∀ o ∈ r.outs σ fr, ∀ tr, (fr[0]'(by omega)).Publishable tr → o.Publishable tr)
    (ha : ∀ σ fr hs tr, ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs)) :
    RuleInvF r (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨ha σ fr hs tr, fun tr' hle _ _ => ?_⟩
  have h0 := fresh_pub (lift3 hle (hfr 0 (by omega)))
  exact ⟨fun c hcm => hc σ fr c hcm tr' h0, fun o hom => ho σ fr o hom tr' h0⟩⟩

theorem initAMF_ok : RuleInvF init_AMF (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [init_AMF, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp only [init_AMF, List.mem_singleton] at ho; subst ho; exact h) (fun σ fr hs tr => by simp [eventInv_mkInstance, init_AMF, ActInv.inv])
theorem initMME_ok : RuleInvF init_MME (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [init_MME, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp only [init_MME, List.mem_singleton] at ho; subst ho; exact h) (fun σ fr hs tr => by simp [eventInv_mkInstance, init_MME, ActInv.inv])
theorem initENB_ok : RuleInvF init_eNB (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [init_eNB, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp only [init_eNB, List.mem_singleton] at ho; subst ho; exact h) (fun σ fr hs tr => by simp [eventInv_mkInstance, init_eNB, ActInv.inv])
theorem initGNB_ok : RuleInvF init_gNB (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [init_gNB, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp only [init_gNB, List.mem_singleton] at ho; subst ho; exact h) (fun σ fr hs tr => by simp [eventInv_mkInstance, init_gNB, ActInv.inv])
theorem createUE_ok : RuleInvF create_UE (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [create_UE, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp [create_UE] at ho) (fun σ fr hs tr => by simp [eventInv_mkInstance, create_UE, ActInv.inv])
theorem connN26_ok : RuleInvF connect_networks_N26 (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [connect_networks_N26, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp [connect_networks_N26] at ho)
    (fun σ fr hs tr => by simp [eventInv_mkInstance, connect_networks_N26, ActInv.inv])
theorem connN2_ok : RuleInvF connect_networks_N2 (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [connect_networks_N2, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp [connect_networks_N2] at ho)
    (fun σ fr hs tr => by simp [eventInv_mkInstance, connect_networks_N2, ActInv.inv])
theorem connS1_ok : RuleInvF connect_networks_S1 (fun _ _ => noL) :=
  initId_ok rfl (fun σ fr c hc tr h => by simp only [connect_networks_S1, List.mem_singleton] at hc; subst hc; exact h)
    (fun σ fr o ho tr h => by simp [connect_networks_S1] at ho)
    (fun σ fr hs tr => by simp [eventInv_mkInstance, connect_networks_S1, ActInv.inv])

/-- The labels and usages of a UE's fresh values: its eNB's S1AP id, and `K_ASME`. -/
def ueL (M S e : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then noL else (fun v => asmeLabel M v, asmeUsage S e)

theorem initUE_ok : RuleInvF init_UE (fun σ i => ueL σ.MME_ID σ.SUPI σ.eNB_ID i) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have hg := hprems (Prem.persistent (LFact.user (Fact.GNB σ.gNB_ID))) (by simp [init_UE])
  simp only [Prem.fact, stateInv_user] at hg
  have hg : σ.gNB_ID.Publishable tr := hg
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = Label.pub ∧ fr[0].HasUsage Usage.nothing tr := hfr 0 (by decide)
  have h1 : fr[1].Invariant tr ∧ fr[1].label tr = asmeLabel σ.MME_ID fr[1] ∧
      fr[1].HasUsage (asmeUsage σ.SUPI σ.eNB_ID) tr := hfr 1 (by decide)
  have hf1 : isFresh fr[1] = true := (hfresh 1 (by decide)).1
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [init_UE]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · refine ⟨fun t x he _ => ⟨MAX, (pair_inj' he).2.symm⟩, fun x he => ?_⟩
      exact (pub_ne (by decide) (pair_inj' he).1).elim
    · refine ⟨fun t x he ht => ?_, fun x he => (pub_ne (by decide) (pair_inj' he).1).elim⟩
      obtain ⟨rfl, -⟩ := pair_inj' he
      rcases ht with ht | ht
      · exact (pub_ne (by decide) ht).elim
      · exact (pub_ne (by decide) ht).elim
  have h0' := fresh_pub (lift3 hle h0)
  have h1' := lift3 hle h1
  have hk : asmeOk fr[1] σ.MME_ID tr' := ⟨hf1, h1'.1, h1'.2.1⟩
  have hg' := Bytes.Publishable.mono_fast _ _ _ hle hg
  intro c hc
  simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fr[1], rfl, hk⟩
  · exact ⟨fr[1], hf1, h1'.1, .inl rfl⟩
  · exact .inl ⟨fr[1], rfl, hf1, h1'.1, h1'.2.2⟩
  · exact ⟨hk, h1'.2.2, rfl, hg'.1⟩
  · exact ⟨⟨fr[1], σ.SUPI, rfl, hk, h1'.2.2⟩, h0', hg'⟩
  · exact ⟨hk, ⟨σ.eNB_ID, h1'.2.2⟩, rfl, rfl, rfl, h0'⟩⟩

theorem revAsme_ok : RuleInvF reveal_k_asme (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym_asme σ.AMF_ID σ.MME_ID σ.SUPI
    ⟪pub "K_ASME", σ.K_ASME⟫))) (by simp [reveal_k_asme])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hd, hk⟩ := (h1 : ∃ K, ⟪pub "K_ASME", σ.K_ASME⟫ = ⟪pub "K_ASME", K⟫ ∧ asmeOk K σ.MME_ID tr)
  obtain ⟨-, rfl⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_ASME", σ.K_ASME⟫ ((reveal_k_asme.actions σ fr).map LAction.user) tr :=
    ⟨fun K' h => by obtain ⟨-, rfl⟩ := pair_inj' h; exact hk.1,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inl (pair_inj' h).1.symm⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_asme], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_asme, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_asme, List.mem_singleton] at ho
    subst ho
    exact asme_pub (asmeOk_later hle hk) (.inr ⟨tr.length, actionAt_of_loggedAt hlog (by simp [reveal_k_asme])⟩)⟩

theorem revAmf_ok : RuleInvF reveal_k_amf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym_amf σ.AMF_ID σ.SUPI
    ⟪pub "K_AMF", σ.K_AMF⟫))) (by simp [reveal_k_amf])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hd, hf, hk, e, hku⟩ := (h1 : ∃ K, ⟪pub "K_AMF", σ.K_AMF⟫ = ⟪pub "K_AMF", KDF K (nh0 K)⟫ ∧
    isFresh K = true ∧ K.Invariant tr ∧ ∃ e, K.HasUsage (asmeUsage σ.SUPI e) tr)
  obtain ⟨-, hka⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_AMF", σ.K_AMF⟫
      ((reveal_k_amf.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨σ.SUPI, K, by simp [reveal_k_amf], hka, hf, hk, e, hku⟩,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inr (.inl (pair_inj' h).1.symm)⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_amf], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_amf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_amf, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
    have hact : ActionAt tr'.erase tr.length (LAction.user (Action.Rev σ.AMF_ID ⟪pub "K_AMF", σ.K_AMF⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_k_amf])
    rw [hka] at hact ⊢
    exact kdf_rev_pub (kdf_Inv hk' (nh0_Inv hk')) ⟨tr.length, _, _, hact⟩⟩

theorem revEnb_ok : RuleInvF reveal_k_enb (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.eNB_ID
    ⟪pub "K_eNB", σ.K_eNB⟫))) (by simp [reveal_k_enb])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hd, hf, hk, hku⟩ : ∃ K, ⟪pub "K_eNB", σ.K_eNB⟫ = ⟪pub "K_eNB", KDF K MAX⟫ ∧
      isFresh K = true ∧ K.Invariant tr ∧ K.HasUsage (asmeUsage σ.SUPI σ.eNB_ID) tr := by
    rcases (h1 : _ ∨ _) with h | ⟨NH, hd, -⟩
    · exact h
    · exact (pub_ne (by decide) (pair_inj' hd).1).elim
  obtain ⟨-, hke⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_eNB", σ.K_eNB⟫ ((reveal_k_enb.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨σ.SUPI, σ.eNB_ID, K, by simp [reveal_k_enb], by simp [reveal_k_enb], hke, hf, hk, hku⟩,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inr (.inr (.inl (pair_inj' h).1.symm))⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_enb], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_enb, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_enb, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
    have hact : ActionAt tr'.erase tr.length (LAction.user (Action.Rev σ.SUPI ⟪pub "K_eNB", σ.K_eNB⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_k_enb])
    rw [hke] at hact ⊢
    exact kdf_rev_pub (kdf_Inv hk' (pub_publishable _ _).1) ⟨tr.length, _, _, hact⟩⟩

theorem revGnb_ok : RuleInvF reveal_k_gnb_star (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.gNB_ID
    ⟪pub "K_gNB_star", σ.K_gNB_star⟫))) (by simp [reveal_k_gnb_star])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨NH, hd, hn, hgi, hgf⟩ : ∃ NH, ⟪pub "K_gNB_star", σ.K_gNB_star⟫ =
      ⟪pub "K_gNB_star", KDF NH σ.gNB_ID⟫ ∧ NH.Invariant tr ∧ σ.gNB_ID.Invariant tr ∧
      isFresh σ.gNB_ID = true := by
    rcases (h1 : _ ∨ _) with ⟨K, hd, -⟩ | h
    · exact (pub_ne (by decide) (pair_inj' hd).1).elim
    · exact h
  obtain ⟨-, hke⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_gNB_star", σ.K_gNB_star⟫ ((reveal_k_gnb_star.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨NH, σ.gNB_ID, hke, hgf, by simp [reveal_k_gnb_star]⟩,
     fun _ _ h => .inr (.inr (.inr (.inr (pair_inj' h).1.symm)))⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_gnb_star], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_gnb_star, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_gnb_star, List.mem_singleton] at ho
    subst ho
    have hact : ActionAt tr'.erase tr.length
        (LAction.user (Action.Rev σ.SUPI ⟪pub "K_gNB_star", σ.K_gNB_star⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_k_gnb_star])
    rw [hke] at hact ⊢
    exact kdf_rev_pub (kdf_Inv (Bytes.Invariant.mono_fast _ _ _ hle hn) (Bytes.Invariant.mono_fast _ _ _ hle hgi))
      ⟨tr.length, _, _, hact⟩⟩

theorem revNh_ok : RuleInvF reveal_nh (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Intermediate_key σ.AMF_ID σ.MME_ID σ.gNB_ID
    ⟪pub "NH", σ.NH⟫))) (by simp [reveal_nh])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hf, hk, hd⟩ := (h1 : ∃ K, isFresh K = true ∧ K.Invariant tr ∧
    (⟪pub "NH", σ.NH⟫ = ⟪pub "NH", nh0 K⟫ ∨
     (⟪pub "NH", σ.NH⟫ = ⟪pub "NH", KDF (KDF K (nh0 K)) MAX⟫ ∧
       hoSession tr.erase (KDF (KDF K (nh0 K)) MAX) σ.AMF_ID)))
  have hnh : σ.NH = nh0 K ∨ σ.NH = KDF (KDF K (nh0 K)) MAX :=
    hd.imp (fun h => (pair_inj' h).2) (fun h => (pair_inj' h.1).2)
  have hri : revInv ⟪pub "NH", σ.NH⟫ ((reveal_nh.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       refine ⟨K, hf, hd.imp (fun h => (pair_inj' h).2) (fun h => ⟨(pair_inj' h.1).2, σ.AMF_ID,
         by simp [reveal_nh], ?_⟩)⟩
       rw [(pair_inj' h.1).2]; exact h.2,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inr (.inr (.inr (.inl (pair_inj' h).1.symm)))⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_nh], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_nh, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_nh, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
    have hact : ActionAt tr'.erase tr.length (LAction.user (Action.Rev σ.AMF_ID ⟪pub "NH", σ.NH⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_nh])
    rcases hnh with hnh | hnh
    · rw [hnh] at hact ⊢
      exact kdf_rev_pub (kdf_Inv hk' (kdf_Inv hk' (kdf_Inv hk' (pub_publishable _ _).1))) ⟨tr.length, _, _, hact⟩
    · rw [hnh] at hact ⊢
      exact kdf_rev_pub (kdf_Inv (kdf_Inv hk' (nh0_Inv hk')) (pub_publishable _ _).1) ⟨tr.length, _, _, hact⟩⟩

theorem enbSnd_ok : RuleInvF enb_snd_ho_required (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_eNB σ.eNB_ID σ.K_eNB σ.MME_ID σ.eNB_UE_S1AP_ID σ.gNB_ID)))
    (by simp [enb_snd_ho_required])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.S1 σ.cid_S1 σ.eNB_ID σ.MME_ID))) (by simp [enb_snd_ho_required])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h2 : σ.cid_S1.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, enb_snd_ho_required], fun tr' hle _ _ => ⟨?_, by simp [enb_snd_ho_required]⟩⟩
  intro c hc
  simp only [enb_snd_ho_required, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact FactInv.inv_later (Fact.St_2_eNB σ.eNB_ID σ.K_eNB σ.MME_ID σ.eNB_UE_S1AP_ID σ.gNB_ID) _ _ hle h1
  · obtain ⟨-, hs1, hg⟩ := (h1 : (∃ K S, _) ∧ _ ∧ _)
    exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hs1, hg⟩)))⟩

theorem mmeRcv_ok : RuleInvF mme_rcv_ho_req_snd_fr_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_MME σ.MME_ID σ.K_ASME σ.NAS_COUNT σ.SUPI σ.NH σ.NCC
    σ.eNB_UE_S1AP_ID))) (by simp [mme_rcv_ho_req_snd_fr_req])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N26 σ.cid_N26 σ.AMF_ID σ.MME_ID)))
    (by simp [mme_rcv_ho_req_snd_fr_req])
  have h4 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_S1 σ.eNB_ID σ.MME_ID
    ⟪pub "ho_required", σ.eNB_UE_S1AP_ID, σ.gNB_ID⟫))) (by simp [mme_rcv_ho_req_snd_fr_req])
  simp only [Prem.fact, stateInv_user] at h1 h3 h4
  obtain ⟨hk, ⟨e, hku⟩, hnh, hnas, hncc, hs1⟩ := (h1 : asmeOk σ.K_ASME σ.MME_ID tr ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  have h3 : σ.cid_N26.Publishable tr := h3
  have hg : σ.gNB_ID.Publishable tr := (h4 : chanInv _ _ _ _).2.2.1.2.2 _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, mme_rcv_ho_req_snd_fr_req], fun tr' hle _ _ =>
    ⟨?_, by simp [mme_rcv_ho_req_snd_fr_req]⟩⟩
  have hk' := asmeOk_later hle hk
  have hs1' := Bytes.Publishable.mono_fast _ _ _ hle hs1
  have hg' := Bytes.Publishable.mono_fast _ _ _ hle hg
  intro c hc
  simp only [mme_rcv_ho_req_snd_fr_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨hk', hnh, hs1'⟩
  · refine ⟨σ.K_ASME, σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI, by (try dsimp only [mme_rcv_ho_req_snd_fr_req.NH_session, mme_rcv_ho_req_snd_fr_req.msgIn, mme_rcv_ho_req_snd_fr_req.msgOut]; rw [hnh]), rfl, hk.1, hk'.2.1, e, ?_⟩
    exact Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hk.2.1) hle hku
  · (try dsimp only [mme_rcv_ho_req_snd_fr_req.NH_session, mme_rcv_ho_req_snd_fr_req.msgIn, mme_rcv_ho_req_snd_fr_req.msgOut]; rw [hnh, hnas, hncc])
    refine ⟨Bytes.Publishable.mono_fast _ _ _ hle h3, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact tuple_Invariant sig_known rfl (by simp)
        (by simp [hk'.2.1, hs1'.1, hg'.1, (pub_publishable _ _).1, nh0_Inv hk'.2.1])
    · intro K s g nas NH ncc he
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq] at this
      rw [← this.2.2.1]; exact hs1'
    · intro a NH c he; exact (tag_ne (by decide) he).elim
    · intro s g he; exact (tag_ne (by decide) he).elim
    · intro tr2 hle2 hsc
      have hkp := asme_pub (asmeOk_later hle2 hk') (.inl hsc)
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hkp, Bytes.Publishable.mono_fast _ _ _ hle2 hs1',
          Bytes.Publishable.mono_fast _ _ _ hle2 hg', pub_publishable _ _, nh0_pub hkp, pub_publishable _ _⟩)⟩

theorem amfRcv_ok : RuleInvP amf_rcv_fr_req_snd_ho_req (fun _ _ => (noL.1, fun _ => noL.2)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hlen hprems hst
  obtain ⟨hh, hmem⟩ := mem_zip_of_length hlen (Prem.persistent (LFact.user (Fact.Handover_Session
    KDF(KDF(σ.K_ASME, σ.NH), pub "MAX_NAS_COUNT")
    ⟪σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI⟫))) (by simp [amf_rcv_fr_req_snd_ho_req])
  have hho : hoSession tr.erase KDF(KDF(σ.K_ASME, σ.NH), pub "MAX_NAS_COUNT") σ.AMF_ID :=
    ⟨hh, _, _, _, _, hst _ hmem⟩
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.gNB_ID σ.AMF_ID)))
    (by simp [amf_rcv_fr_req_snd_ho_req])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Handover_Session
    KDF(KDF(σ.K_ASME, σ.NH), pub "MAX_NAS_COUNT")
    ⟪σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI⟫))) (by simp [amf_rcv_fr_req_snd_ho_req])
  have h5 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_N26 σ.MME_ID σ.AMF_ID
    ⟪pub "fr_req", σ.K_ASME, σ.eNB_UE_S1AP_ID, σ.gNB_ID, σ.NAS_COUNT, σ.NH, σ.NCC⟫)))
    (by simp [amf_rcv_fr_req_snd_ho_req])
  simp only [Prem.fact, stateInv_user] at h3 h4 h5
  have h3 : σ.cid_N2.Publishable tr := h3
  obtain ⟨K, A, M, g, e, S, hn, ht, hf, hk, e', hku⟩ := (h4 : ∃ K A M g e S, _)
  obtain ⟨hn1, -⟩ := kdf_inj hn
  obtain ⟨rfl, hnh⟩ := kdf_inj hn1
  obtain ⟨-, -, -, -, rfl⟩ := tuple5_inj ht
  have hs1 : σ.eNB_UE_S1AP_ID.Publishable tr := (h5 : chanInv _ _ _ _).2.2.1.1 _ _ _ _ _ _ rfl
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [amf_rcv_fr_req_snd_ho_req, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨fun t x he _ => ⟨σ.NH, (pair_inj' he).2.symm⟩, fun x he => (pub_ne (by decide) (pair_inj' he).1).elim⟩
    · refine ⟨fun t x he ht => ?_, fun x he => (pub_ne (by decide) (pair_inj' he).1).elim⟩
      obtain ⟨rfl, -⟩ := pair_inj' he
      rcases ht with ht | ht
      · exact (pub_ne (by decide) ht).elim
      · exact (pub_ne (by decide) ht).elim
  · have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
    have h0' := Bytes.Publishable.mono_fast _ _ _ hle h0
    have hkg : (KDF (KDF σ.K_ASME (nh0 σ.K_ASME)) MAX).Invariant tr' :=
      kdf_Inv (kdf_Inv hk' (nh0_Inv hk')) (pub_publishable _ _).1
    intro c hc
    simp only [amf_rcv_fr_req_snd_ho_req, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hkd0 : kdEv tr'.erase σ.K_ASME KDF(σ.K_ASME, σ.NH) :=
      ⟨tr.length, actionAt_of_loggedAt hlog (a := Action.KeyDerived ⟪pub "K_AMF", KDF(σ.K_ASME, σ.NH)⟫ σ.K_ASME)
        (by simp [amf_rcv_fr_req_snd_ho_req]),
       actionAt_of_loggedAt hlog (a := Action.KeyDerived ⟪pub "NH", KDF (KDF(σ.K_ASME, σ.NH)) MAX⟫ KDF(σ.K_ASME, σ.NH))
        (by simp [amf_rcv_fr_req_snd_ho_req])⟩
    have hho' := hoSession_later (Trace.erase.mono _ _ hle) hho
    rw [hnh] at hkd0 hho'
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hs1, ?_⟩
      (try dsimp only [amf_rcv_fr_req_snd_ho_req.AMF_UE_NGAP_ID, amf_rcv_fr_req_snd_ho_req.K_AMF, amf_rcv_fr_req_snd_ho_req.K_gNB, amf_rcv_fr_req_snd_ho_req.NCC_new, amf_rcv_fr_req_snd_ho_req.NCC_out, amf_rcv_fr_req_snd_ho_req.NH_new, amf_rcv_fr_req_snd_ho_req.NH_out, amf_rcv_fr_req_snd_ho_req.msgIn, amf_rcv_fr_req_snd_ho_req.msgOut]; rw [hnh])
      exact ⟨rfl, hho', hkd0⟩
    · (try dsimp only [amf_rcv_fr_req_snd_ho_req.AMF_UE_NGAP_ID, amf_rcv_fr_req_snd_ho_req.K_AMF, amf_rcv_fr_req_snd_ho_req.K_gNB, amf_rcv_fr_req_snd_ho_req.NCC_new, amf_rcv_fr_req_snd_ho_req.NCC_out, amf_rcv_fr_req_snd_ho_req.NH_new, amf_rcv_fr_req_snd_ho_req.NH_out, amf_rcv_fr_req_snd_ho_req.msgIn, amf_rcv_fr_req_snd_ho_req.msgOut]; rw [hnh])
      exact ⟨σ.K_ASME, rfl, hf, hk', e',
        Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hk) hle hku⟩
    · (try dsimp only [amf_rcv_fr_req_snd_ho_req.AMF_UE_NGAP_ID, amf_rcv_fr_req_snd_ho_req.K_AMF, amf_rcv_fr_req_snd_ho_req.K_gNB, amf_rcv_fr_req_snd_ho_req.NCC_new, amf_rcv_fr_req_snd_ho_req.NCC_out, amf_rcv_fr_req_snd_ho_req.NH_new, amf_rcv_fr_req_snd_ho_req.NH_out, amf_rcv_fr_req_snd_ho_req.msgIn, amf_rcv_fr_req_snd_ho_req.msgOut]; rw [hnh])
      exact ⟨σ.K_ASME, hf, hk', .inr ⟨rfl, hho'⟩⟩
    · (try dsimp only [amf_rcv_fr_req_snd_ho_req.AMF_UE_NGAP_ID, amf_rcv_fr_req_snd_ho_req.K_AMF, amf_rcv_fr_req_snd_ho_req.K_gNB, amf_rcv_fr_req_snd_ho_req.NCC_new, amf_rcv_fr_req_snd_ho_req.NCC_out, amf_rcv_fr_req_snd_ho_req.NH_new, amf_rcv_fr_req_snd_ho_req.NH_out, amf_rcv_fr_req_snd_ho_req.msgIn, amf_rcv_fr_req_snd_ho_req.msgOut]; rw [hnh])
      refine ⟨Bytes.Publishable.mono_fast _ _ _ hle h3, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact tuple_Invariant sig_known rfl (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨(pub_publishable _ _).1, h0'.1, hkg, (pub_publishable _ _).1⟩)
      · intro K s g nas NH ncc he; exact (tag_ne (by decide) he).elim
      · intro a NH c he
        have := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq] at this
        rw [← this.2.1]; exact h0'
      · intro s g he; exact (tag_ne (by decide) he).elim
      · intro tr2 hle2 hsc
        exact tuple_pub (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨pub_publishable _ _, Bytes.Publishable.mono_fast _ _ _ hle2 h0',
            kgnb_pub (Bytes.Invariant.mono_fast _ _ _ hle2 hkg)
              (hoSession_later (Trace.erase.mono _ _ (Trace.le_trans _ _ _ hle hle2)) (hnh ▸ hho)) hsc,
            pub_publishable _ _⟩)
  · intro o ho
    simp only [amf_rcv_fr_req_snd_ho_req, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle h0⟩

theorem gnbRcv_ok : RuleInvF gnb_rcv_ho_req_snd_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.GNB σ.gNB_ID))) (by simp [gnb_rcv_ho_req_snd_ack])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.gNB_ID σ.AMF_ID)))
    (by simp [gnb_rcv_ho_req_snd_ack])
  have h4 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_N2 σ.AMF_ID σ.gNB_ID
    ⟪pub "ho_req", σ.AMF_UE_NGAP_ID, σ.NH, σ.NCC⟫))) (by simp [gnb_rcv_ho_req_snd_ack])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [gnb_rcv_ho_req_snd_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h4 h5
  have h1 : σ.gNB_ID.Publishable tr := h1
  have h2 : σ.cid_N2.Publishable tr := h2
  have h4 : chanInv σ.cid_N2 σ.AMF_ID ⟪pub "ho_req", σ.AMF_UE_NGAP_ID, σ.NH, σ.NCC⟫ tr := h4
  have hid := h4.2.2.1.2.1 _ _ _ rfl
  have hnh : σ.NH.Invariant tr := tuple_args_Invariant sig_known rfl h4.2.1 σ.NH (by simp)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [gnb_rcv_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · refine ⟨fun t x he ht => ?_, fun x he => ⟨σ.gNB_ID, (pair_inj' he).2.symm⟩⟩
      obtain ⟨rfl, -⟩ := pair_inj' he
      rcases ht with ht | ht
      · exact (pub_ne (by decide) ht).elim
      · exact (pub_ne (by decide) ht).elim
  · intro c hc
    simp only [gnb_rcv_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨⟨σ.NH, rfl⟩, hwf.1⟩
    · exact .inr ⟨σ.NH, rfl, Bytes.Invariant.mono_fast _ _ _ hle hnh,
        (Bytes.Publishable.mono_fast _ _ _ hle h1).1, hwf.1⟩
    · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (Bytes.Publishable.mono_fast _ _ _ hle
        (tuple_pub (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨pub_publishable _ _, hid, h0, h5⟩)))
  · intro o ho
    simp only [gnb_rcv_ho_req_snd_ack, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle h0⟩

theorem amfAck_ok : RuleInvF amf_rcv_ack_snd_fr_res (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_AMF σ.AMF_ID σ.K_ASME σ.K_AMF σ.NH_new σ.NCC_new
    σ.eNB_UE_S1AP_ID σ.gNB_ID σ.AMF_UE_NGAP_ID))) (by simp [amf_rcv_ack_snd_fr_res])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N26 σ.cid_N26 σ.AMF_ID σ.MME_ID)))
    (by simp [amf_rcv_ack_snd_fr_res])
  simp only [Prem.fact, stateInv_user] at h1 h3
  have h1 : σ.eNB_UE_S1AP_ID.Publishable tr ∧ amfSt σ.AMF_ID σ.K_ASME σ.K_AMF tr := h1
  have h3 : σ.cid_N26.Publishable tr := h3
  refine ⟨by simp [eventInv_mkInstance, amf_rcv_ack_snd_fr_res], fun tr' hle _ _ =>
    ⟨?_, by simp [amf_rcv_ack_snd_fr_res]⟩⟩
  intro c hc
  simp only [amf_rcv_ack_snd_fr_res, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact amfSt_later hle h1.2
  · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h3) (Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, h1.1⟩)))⟩

theorem mmeRes_ok : RuleInvF mme_rcv_fr_res_snd_ho_cmd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_MME σ.MME_ID σ.K_ASME σ.NAS_COUNT σ.NH σ.NCC σ.AMF_ID
    σ.gNB_ID σ.eNB_ID σ.SUPI σ.eNB_UE_S1AP_ID))) (by simp [mme_rcv_fr_res_snd_ho_cmd])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.S1 σ.cid_S1 σ.eNB_ID σ.MME_ID)))
    (by simp [mme_rcv_fr_res_snd_ho_cmd])
  simp only [Prem.fact, stateInv_user] at h1 h3
  have hs1 : σ.eNB_UE_S1AP_ID.Publishable tr := (h1 : _ ∧ _ ∧ _).2.2
  have h3 : σ.cid_S1.Publishable tr := h3
  refine ⟨by simp [eventInv_mkInstance, mme_rcv_fr_res_snd_ho_cmd], fun tr' hle _ _ =>
    ⟨?_, by simp [mme_rcv_fr_res_snd_ho_cmd]⟩⟩
  intro c hc
  simp only [mme_rcv_fr_res_snd_ho_cmd, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h3) (Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hs1⟩)))⟩

/-- An encryption of a publishable message is publishable (under any key). -/
theorem senc_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Invariant tr)
    (hp : AppPreds.encPredK k (k.usage tr) m tr) : senc(m, k).Publishable tr := by
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, hp⟩)

theorem enbFwd_ok : RuleInvP enb_fwd_ho_cmd (fun _ _ => (noL.1, fun _ => noL.2)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_eNB σ.eNB_ID σ.K_eNB σ.MME_ID σ.eNB_UE_S1AP_ID σ.gNB_ID)))
    (by simp [enb_fwd_ho_cmd])
  obtain ⟨hh1, hmem1⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.St_2_eNB σ.eNB_ID σ.K_eNB
    σ.MME_ID σ.eNB_UE_S1AP_ID σ.gNB_ID))) (by simp [enb_fwd_ho_cmd])
  obtain ⟨hh3, hmem3⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.RcvS σ.cid_S1 σ.MME_ID σ.eNB_ID
    ⟪pub "ho_cmd", σ.eNB_UE_S1AP_ID⟫))) (by simp [enb_fwd_ho_cmd])
  have hfw : enbFwd tr.erase σ.K_eNB σ.gNB_ID :=
    ⟨hh1, σ.eNB_ID, σ.MME_ID, σ.eNB_UE_S1AP_ID, hst _ hmem1, hh3, σ.cid_S1, hst _ hmem3⟩
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨K, S, hke, hk, hku⟩, hs1, hg⟩ := (h1 : (∃ K S, _) ∧ _ ∧ _)
  refine ⟨by simp [eventInv_mkInstance, enb_fwd_ho_cmd], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [enb_fwd_ho_cmd, List.mem_singleton] at hc
    subst hc
    exact ⟨K, S, hke, asmeOk_later hle hk,
      Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hk.2.1) hle hku⟩
  · intro o ho
    simp only [enb_fwd_ho_cmd, List.mem_singleton] at ho
    subst ho
    have hk' := asmeOk_later hle hk
    refine senc_pub (Bytes.Publishable.mono_fast _ _ _ hle (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hg⟩))) ?_ ?_
    · rw [hke]; exact kdf_Inv hk'.2.1 (pub_publishable _ _).1
    · refine ⟨fun K' _ g hm => ?_, fun hm => (pair_ne_pub hm).elim⟩
      obtain ⟨-, rfl⟩ := pair_inj' hm
      exact enbFwd_later (Trace.erase.mono _ _ hle) hfw⟩

theorem ueRcv_ok : RuleInvF ue_rcv_ho_cmd_snd_ho_complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have hgf : isFresh σ.gNB_ID = true := by simp only [ue_rcv_ho_cmd_snd_ho_complete] at hwf; simp only [hwf]
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.K_ASME σ.K_eNB σ.NH σ.MME_ID σ.gNB_ID σ.eNB_ID)))
    (by simp [ue_rcv_ho_cmd_snd_ho_complete])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hk, hku, hnh, hg⟩ := (h1 : asmeOk σ.K_ASME σ.MME_ID tr ∧ _ ∧ _ ∧ _)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun t x he ht => ?_, fun x he => ⟨σ.gNB_ID, (pair_inj' he).2.symm⟩⟩
    obtain ⟨rfl, -⟩ := pair_inj' he
    rcases ht with ht | ht
    · exact (pub_ne (by decide) ht).elim
    · exact (pub_ne (by decide) ht).elim
  · intro c hc
    simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_singleton] at hc
    subst hc
    exact ⟨asmeOk_later hle hk,
      Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hk.2.1) hle hku, by (try dsimp only [ue_rcv_ho_cmd_snd_ho_complete.K_AMF, ue_rcv_ho_cmd_snd_ho_complete.K_gNB, ue_rcv_ho_cmd_snd_ho_complete.K_gNB_star, ue_rcv_ho_cmd_snd_ho_complete.msgIn, ue_rcv_ho_cmd_snd_ho_complete.msgOut]; rw [hnh]),
      rfl, hgf⟩
  · intro o ho
    simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk.2.1
    refine senc_pub (tuple_pub (by simp) (by simp [pub_publishable])) ?_
      ⟨fun K' _ g hm => (pair_ne_pub hm.symm).elim, fun _ => ⟨σ.SUPI, σ.gNB_ID, tr.length,
        actionAt_of_loggedAt hlog (by simp [ue_rcv_ho_cmd_snd_ho_complete])⟩⟩
    (try dsimp only [ue_rcv_ho_cmd_snd_ho_complete.K_AMF, ue_rcv_ho_cmd_snd_ho_complete.K_gNB, ue_rcv_ho_cmd_snd_ho_complete.K_gNB_star, ue_rcv_ho_cmd_snd_ho_complete.msgIn, ue_rcv_ho_cmd_snd_ho_complete.msgOut]; rw [hnh])
    exact kdf_Inv (kdf_Inv (kdf_Inv hk' (nh0_Inv hk')) (pub_publishable _ _).1) (Bytes.Invariant.mono_fast _ _ _ hle hg)⟩

theorem gnbCompl_ok : RuleInvF gnb_rcv_ho_complete_snd_ho_notify (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.gNB_ID σ.AMF_ID)))
    (by simp [gnb_rcv_ho_complete_snd_ho_notify])
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_gNB σ.gNB_ID σ.K_gNB_star σ.NH σ.NCC σ.AMF_UE_NGAP_ID
    σ.gNB_UE_ID))) (by simp [gnb_rcv_ho_complete_snd_ho_notify])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h2 : σ.cid_N2.Publishable tr := h2
  have h1 : (∃ NH, σ.K_gNB_star = KDF NH σ.gNB_ID) ∧ isFresh σ.gNB_ID = true := h1
  refine ⟨by simp [eventInv_mkInstance, gnb_rcv_ho_complete_snd_ho_notify, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [gnb_rcv_ho_complete_snd_ho_notify]⟩⟩
  intro c hc
  simp only [gnb_rcv_ho_complete_snd_ho_notify, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h1
  · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (by simpa [tuple] using pub_publishable "handover_notify" tr')⟩

theorem amfNotify_ok : RuleInvF amf_rcv_ho_notify (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_AMF σ.AMF_ID σ.K_ASME σ.K_AMF σ.NH_new σ.NCC_new
    σ.eNB_UE_S1AP_ID σ.gNB_ID σ.AMF_UE_NGAP_ID))) (by simp [amf_rcv_ho_notify])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : amfSt σ.AMF_ID σ.K_ASME σ.K_AMF tr := h1
  refine ⟨by simp [eventInv_mkInstance, amf_rcv_ho_notify, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [amf_rcv_ho_notify]⟩⟩
  intro c hc
  simp only [amf_rcv_ho_notify, List.mem_singleton] at hc
  subst hc
  exact amfSt_later hle h1⟩

theorem hoComplete_ok : RuleInvF handover_complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_AMF σ.AMF_ID σ.K_ASME σ.K_AMF))) (by simp [handover_complete])
  have h3 := hprems (Prem.linear (LFact.user (Fact.St_3_eNB σ.eNB_ID σ.K_eNB σ.MME_ID σ.eNB_UE_S1AP_ID σ.gNB_ID)))
    (by simp [handover_complete])
  have h5 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.SUPI σ.K_ASME σ.K_AMF σ.K_gNB_star σ.MME_ID σ.gNB_ID
    σ.eNB_ID))) (by simp [handover_complete])
  simp only [Prem.fact, stateInv_user] at h1 h3 h5
  have h1 : amfSt σ.AMF_ID σ.K_ASME σ.K_AMF tr := h1
  obtain ⟨Ke, Se, hke, hke', hkue⟩ := (h3 : ∃ K S, _)
  obtain ⟨hk, hku, hka, hks, hgf⟩ := (h5 : asmeOk σ.K_ASME σ.MME_ID tr ∧ _ ∧ _ ∧ _ ∧ _)
  have tag : ∀ {a b : String} {x y : Bytes}, a ≠ b → ⟪pub a, x⟫ ≠ ⟪pub b, y⟫ :=
    fun hne h => pub_ne hne (pair_inj' h).1
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [handover_complete], by simp [handover_complete]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [handover_complete, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  · refine ⟨fun K h => ?_, fun _ h => (tag (by decide) h).elim, fun _ h => (tag (by decide) h).elim,
      fun _ h => (tag (by decide) h).elim⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    exact ⟨σ.MME_ID, hk, by simp [handover_complete]⟩
  · refine ⟨fun _ h => (tag (by decide) h).elim, fun p h => ?_, fun _ h => (tag (by decide) h).elim,
      fun _ h => (tag (by decide) h).elim⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    exact ⟨σ.K_ASME, σ.MME_ID, σ.SUPI, σ.eNB_ID, hka, hk, hku, by simp [handover_complete], by simp [handover_complete]⟩
  · refine ⟨fun _ h => (tag (by decide) h).elim, fun _ h => (tag (by decide) h).elim, fun r h => ?_,
      fun _ h => (tag (by decide) h).elim⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    exact ⟨Ke, σ.MME_ID, Se, σ.eNB_ID, hke, hke', hkue, by simp [handover_complete], by simp [handover_complete]⟩
  · refine ⟨fun _ h => (tag (by decide) h).elim, fun _ h => (tag (by decide) h).elim,
      fun _ h => (tag (by decide) h).elim, fun s h => ?_⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    refine ⟨σ.K_ASME, σ.MME_ID, σ.SUPI, σ.eNB_ID, σ.gNB_ID, σ.AMF_ID, by rw [hks, hka], hgf, hk, hku,
      by rw [← hka]; exact h1, ?_, ?_, ?_, ?_⟩ <;> simp [handover_complete]⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_ok.toU.toP⟩
  · exact ⟨_, receive_ok.toU.toP⟩
  · exact ⟨_, cin_ok.toU.toP⟩
  · exact ⟨_, cout_ok.toU.toP⟩
  · exact ⟨_, initAMF_ok.toU.toP⟩
  · exact ⟨_, initMME_ok.toU.toP⟩
  · exact ⟨_, initENB_ok.toU.toP⟩
  · exact ⟨_, initGNB_ok.toU.toP⟩
  · exact ⟨_, createUE_ok.toU.toP⟩
  · exact ⟨_, initUE_ok.toU.toP⟩
  · exact ⟨_, connN26_ok.toU.toP⟩
  · exact ⟨_, connN2_ok.toU.toP⟩
  · exact ⟨_, connS1_ok.toU.toP⟩
  · exact ⟨_, revAsme_ok.toU.toP⟩
  · exact ⟨_, revAmf_ok.toU.toP⟩
  · exact ⟨_, revEnb_ok.toU.toP⟩
  · exact ⟨_, revGnb_ok.toU.toP⟩
  · exact ⟨_, revNh_ok.toU.toP⟩
  · exact ⟨_, enbSnd_ok.toU.toP⟩
  · exact ⟨_, mmeRcv_ok.toU.toP⟩
  · exact ⟨_, amfRcv_ok⟩
  · exact ⟨_, gnbRcv_ok.toU.toP⟩
  · exact ⟨_, amfAck_ok.toU.toP⟩
  · exact ⟨_, mmeRes_ok.toU.toP⟩
  · exact ⟨_, enbFwd_ok⟩
  · exact ⟨_, ueRcv_ok.toU.toP⟩
  · exact ⟨_, gnbCompl_ok.toU.toP⟩
  · exact ⟨_, amfNotify_ok.toU.toP⟩
  · exact ⟨_, hoComplete_ok.toU.toP⟩

/-! ## The secrecy lemmas -/

theorem not_fresh_kdf {a b : Bytes} : ¬ isFresh (KDF a b) = true := by rw [kdf_not_fresh]; decide

/-- What `HasUsage` at a prefix gives on the trace: the usage, or a corrupt label. -/
theorem usage_or_corrupt {trP : ProofTrace} {j : Nat} {x : Bytes} {u : Usage} (hw : x.WellFormed (trP.prefix j))
    (h : x.HasUsage u (trP.prefix j)) : x.usage trP = u ∨ (x.label trP).IsCorrupt trP.erase := by
  rcases h with hu | hc
  · exact .inl (by rw [← Bytes.usage.mono x _ _ (Trace.prefix_le trP j) hw]; exact hu)
  · refine .inr ?_
    have := corrupt_of_canFlow hc
    rw [label_trP hw] at this
    exact (x.label trP).isCorrupt_mono _ _ (prefix_erase_le trP j) this

/-- The label of a `K_ASME` on the trace. -/
theorem asme_trP {trP : ProofTrace} {j : Nat} {K M : Bytes} (h : asmeOk K M (trP.prefix j)) :
    K.label trP = asmeLabel M K := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2

/-- A known key derivation: revealed, or all its arguments' labels are corrupt. -/
theorem known_kdf {trP : ProofTrace} (hinv : trP.Invariant) {k : Nat} {a b : Bytes}
    (hk : ActionAt trP.erase k (LAction.K (KDF a b) : LAction Action)) :
    (kdfLabelH [a, b]).IsCorrupt trP.erase ∨ ((a.label trP).IsCorrupt trP.erase ∧ (b.label trP).IsCorrupt trP.erase) := by
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hk
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki)] at hkc
  have hkc' : ((node "KDF" [a, b]).label trP).IsCorrupt trP.erase := by rw [← ek]; exact hkc
  rcases kdf_corrupt (c := "KDF") kdf_role (by decide) hkc' with h | h
  · exact .inl h
  · exact .inr ⟨h a (by simp), h b (by simp)⟩


/-! ## The handover session of a `K_gNB` is unique (D81)

A stored `!Handover_Session(K_gNB, <A, M, g, e, S>)` is a conclusion of the MME's step, which consumes
the MME's `St_1_MME(M, K_ASME, …)` with `K_gNB = KDF(KDF(K_ASME, NH), 'MAX')`; that fact is a
conclusion of `init_UE`, whose `K_ASME` is fresh, so it is stored once; the trace is linear, so one
step consumes it. Hence one session per `K_gNB` (Tamarin's injective-fact reasoning, from the origin
lemmas). -/

section Origin

variable {es : List (Entry Fact Action)}

theorem es_of_hoSession {K A : Bytes} (h : hoSession (build es) K A) :
    ∃ (i : Nat) (M g e S : Bytes), es[i]? = some (.st (.user (Fact.Handover_Session K ⟪A, M, g, e, S⟫))) := by
  obtain ⟨i, M, g, e, S, hi⟩ := h
  rw [at?_build_st trace_disjoint] at hi
  refine ⟨i, M, g, e, S, ?_⟩
  cases he : es[i]? with
  | none => simp [he] at hi
  | some en => cases en <;> simp_all [Entry.st?]

/-- A stored `St_1_MME` is a conclusion of `init_UE`, whose `K_ASME` is its second fresh value. -/
theorem st1mme_prod (hes : ReachableE rules es) {u : Nat} {M K nas S NH ncc s : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_MME M K nas S NH ncc s)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ K = freshValue (p.length + 1) 32 ∧ u = p.length + init_UE.nFresh + 1 + 5 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 5, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_MME.injEq] at hf
    refine ⟨pre, σ, hs, hstep, ?_, rfl⟩
    rw [← hf.2.1]
    (try dsimp only [init_UE.K_ASME, init_UE.eNB_UE_S1AP_ID, init_UE.K_eNB, init_UE.NH, init_UE.NAS_COUNT, init_UE.NCC])
    exact freshVec_get _ _ 1 (by decide)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp at hf

/-- A stored handover session is the second conclusion of an MME step that consumed a `St_1_MME`. -/
theorem hs_prod (hes : ReachableE rules es) {i : Nat} {K tup : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.Handover_Session K tup)))) :
    ∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (M K0 nas S NH ncc s : Bytes),
      es[e]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
      es[u]? = some (.st (.user (Fact.St_1_MME M K0 nas S NH ncc s))) ∧
      K = KDF (KDF K0 NH) MAX ∧ i = e + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  have hln : hs.length = 4 := by have := hstep.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  match hs, hln with
  | [u, u1, u2, u3], _ =>
    obtain ⟨-, hu⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    simp only [mme_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu
    simp only [mme_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Handover_Session.injEq] at hf
      refine ⟨pre.length + mme_rcv_ho_req_snd_fr_req.nFresh, _, u, σ.MME_ID, σ.K_ASME, σ.NAS_COUNT, σ.SUPI, σ.NH,
        σ.NCC, σ.eNB_UE_S1AP_ID, hstep.event, by simp [Rule.instAt, mkInstance, mme_rcv_ho_req_snd_fr_req, Prem.isLinear],
        hu, ?_, by omega⟩
      rw [← hf.1]
    | 0, _ | 2, _ => simp at hf

/-- **Two stored handover sessions of one `K_gNB` are the same session.** -/
theorem hs_unique (hes : ReachableE rules es) (hl : LinearE es) {i i' : Nat} {K tup tup' : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.Handover_Session K tup))))
    (hi' : es[i']? = some (.st (.user (Fact.Handover_Session K tup')))) : tup = tup' := by
  obtain ⟨e, ri, u, M, K0, nas, S, NH, ncc, s, he, hlu, hu, hK, rfl⟩ := hs_prod hes hi
  obtain ⟨e', ri', u', M', K0', nas', S', NH', ncc', s', he', hlu', hu', hK', rfl⟩ := hs_prod hes hi'
  obtain ⟨h1, -⟩ := kdf_inj (hK.symm.trans hK')
  obtain ⟨rfl, -⟩ := kdf_inj h1
  obtain ⟨p, σ, hs, hst, hk, rfl⟩ := st1mme_prod hes hu
  obtain ⟨p', σ', hs', hst', hk', rfl⟩ := st1mme_prod hes hu'
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hk.symm.trans hk')
  rw [← hp] at hlu'
  obtain ⟨rfl, -⟩ := hl _ _ 0 0 _ _ _ he he' hlu hlu'
  rw [hi] at hi'
  simpa using hi'

end Origin

/-- **`secret_k_asme`**: a known `K_ASME` was revealed to the handover's MME, or the MME's channels
    were compromised. -/
theorem secret_k_asme_proof : secret_k_asme := by
  rintro tr h - - q i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨M, hk, hM⟩ := hsec.1 q rfl
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K q : LAction Action)
  · obtain ⟨k, hkk⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hkk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), asme_trP hk] at hkc
    rcases hkc with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact .inr (.inr ⟨M, j, hj, ri, hri, hM⟩)
    · exact .inr (.inl ⟨M, j, hj, ri, hri, hM⟩)
  · exact .inl hK

/-- **`secret_k_amf`**: a known `K_AMF = KDF(K_ASME, NH)` was revealed to the handover's UE (its
    SUPI, which the usage of `K_ASME` names), or `K_ASME` was. -/
theorem secret_k_amf_proof : secret_k_amf := by
  rintro tr h - - p q i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨K, M, S, e, rfl, hk, hku, hM, hS⟩ := hsec.2.1 p rfl
  obtain ⟨rj, hrj, -, hkd⟩ := act_inv hinv hj
  obtain ⟨y, hy⟩ := hkd.1 _ _ rfl (.inl rfl)
  obtain ⟨rfl, -⟩ := kdf_inj hy
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := asme_trP hk
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K (KDF K (nh0 K)) : LAction Action)
  · obtain ⟨k, hkk⟩ := hK
    have key : (asmeLabel M K).IsCorrupt trP.erase ∨
        ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K (nh0 K)⟫)) := by
      rcases known_kdf hinv hkk with hkdf | hall
      · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
        · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
          rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
          · exact absurd (hrev.1 _ rfl) not_fresh_kdf
          · obtain ⟨S', K', hmem', hx, -, hki', e', hku'⟩ := hrev.2.1 _ rfl
            obtain ⟨rfl, -⟩ := kdf_inj hx
            rcases usage_or_corrupt hkw hku with hu | hc
            · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
              · obtain ⟨rfl, -⟩ := asmeUsage_inj (hu'.symm.trans hu)
                exact .inr ⟨k', rk, hrk, hmem'⟩
              · rw [hlab] at hc; exact .inl hc
            · rw [hlab] at hc; exact .inl hc
          · obtain ⟨S', e', K', -, -, hx, -⟩ := hrev.2.2.1 _ rfl
            exact absurd (kdf_inj hx).2 kdf_ne_pub
          · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
            rcases hx with hx | hx
            · obtain ⟨rfl, hx2⟩ := kdf_inj hx
              obtain ⟨-, hx3⟩ := kdf_inj hx2
              exact absurd (kdf_inj hx3).2 kdf_ne_pub
            · exact absurd (kdf_inj hx.1).1 (fresh_ne_kdf hk.1)
          · obtain ⟨NH, g, hx, hg, -⟩ := hrev.2.2.2.2.1 _ rfl
            obtain ⟨-, rfl⟩ := kdf_inj hx
            exact absurd hg not_fresh_kdf
        · simp only [List.cons.injEq] at hcd
          exact absurd hcd.2.1 kdf_ne_pub
      · have hc := hall.1
        rw [hlab] at hc
        exact .inl hc
    rcases key with (⟨j', hj'⟩ | ⟨j', hj'⟩) | ⟨k', hk'⟩
    · exact .inr (.inr (.inr ⟨M, j', hj', ri, hri, hM⟩))
    · exact .inr (.inr (.inl ⟨M, j', hj', ri, hri, hM⟩))
    · exact .inr (.inl ⟨S, k', hk', ri, hri, hS⟩)
  · exact .inl hK

/-- **`secret_k_enb`**: a known `K_eNB = KDF(K_ASME, 'MAX_NAS_COUNT')` was revealed to the handover's
    eNB (which the usage of `K_ASME` names), or `K_ASME` was. -/
theorem secret_k_enb_proof : secret_k_enb := by
  rintro tr h - - q r i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨K, M, S, e, rfl, hk, hku, hM, he⟩ := hsec.2.2.1 r rfl
  obtain ⟨rj, hrj, -, hkd⟩ := act_inv hinv hj
  obtain ⟨y, hy⟩ := hkd.1 _ _ rfl (.inr rfl)
  obtain ⟨rfl, -⟩ := kdf_inj hy
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := asme_trP hk
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K (KDF K MAX) : LAction Action)
  · obtain ⟨k, hkk⟩ := hK
    have key : (asmeLabel M K).IsCorrupt trP.erase ∨
        ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev e ⟪pub "K_eNB", KDF K MAX⟫)) := by
      rcases known_kdf hinv hkk with hkdf | hall
      · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
        · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
          rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
          · exact absurd (hrev.1 _ rfl) not_fresh_kdf
          · obtain ⟨S', K', -, hx, -⟩ := hrev.2.1 _ rfl
            exact absurd (kdf_inj hx).2.symm kdf_ne_pub
          · obtain ⟨S', e', K', -, hmem', hx, -, hki', hku'⟩ := hrev.2.2.1 _ rfl
            obtain ⟨rfl, -⟩ := kdf_inj hx
            rcases usage_or_corrupt hkw hku with hu | hc
            · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
              · obtain ⟨-, rfl⟩ := asmeUsage_inj (hu'.symm.trans hu)
                exact .inr ⟨k', rk, hrk, hmem'⟩
              · rw [hlab] at hc; exact .inl hc
            · rw [hlab] at hc; exact .inl hc
          · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
            rcases hx with hx | hx
            · exact absurd (kdf_inj hx).2.symm kdf_ne_pub
            · exact absurd (kdf_inj hx.1).1 (fresh_ne_kdf hk.1)
          · obtain ⟨NH, g, hx, hg, -⟩ := hrev.2.2.2.2.1 _ rfl
            obtain ⟨-, rfl⟩ := kdf_inj hx
            exact absurd hg (by rw [pub_not_fresh]; decide)
        · simp only [List.cons.injEq] at hcd
          exact absurd hcd.1 (fresh_ne_kdf hk.1)
      · have hc := hall.1
        rw [hlab] at hc
        exact .inl hc
    rcases key with (⟨j', hj'⟩ | ⟨j', hj'⟩) | ⟨k', hk'⟩
    · exact .inr (.inr (.inr ⟨M, j', hj', ri, hri, hM⟩))
    · exact .inr (.inr (.inl ⟨M, j', hj', ri, hri, hM⟩))
    · exact .inr (.inl ⟨e, k', hk', ri, hri, he⟩)
  · exact .inl hK

/-- A corrupt key derivation: revealed, or all its arguments' labels are corrupt. -/
theorem corrupt_kdf {trP : ProofTrace} {a b : Bytes} (hc : ((KDF a b).label trP).IsCorrupt trP.erase) :
    (kdfLabelH [a, b]).IsCorrupt trP.erase ∨ ((a.label trP).IsCorrupt trP.erase ∧ (b.label trP).IsCorrupt trP.erase) := by
  have hkc' : ((node "KDF" [a, b]).label trP).IsCorrupt trP.erase := by rw [← ek]; exact hc
  rcases kdf_corrupt (c := "KDF") kdf_role (by decide) hkc' with h | h
  · exact .inl h
  · exact .inr ⟨h a (by simp), h b (by simp)⟩

theorem max_not_fresh : ¬ isFresh MAX = true := by
  show ¬ isFresh (pub "MAX_NAS_COUNT") = true
  rw [pub_not_fresh]; decide

/-- **`secret_k_gnb_star`**, with the stored handover sessions (D81): a known `K_gNB*` = `KDF(K_gNB,
    gNB)` was revealed to its gNB; or `K_gNB` was revealed (to the AMF of its session) or sent over a
    compromised N2 channel of that AMF; or `K_AMF` was revealed to the UE, or `K_ASME` to the MME, or
    the MME's channels were compromised. The session's AMF is the handover's: one session per
    `K_gNB` (`hs_unique`). -/
theorem secret_k_gnb_star_proof : secret_k_gnb_star := by
  rintro tr h hlin - s t i j ⟨hi, hj⟩
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  have huniq : ∀ {K A A' : Bytes}, hoSession trP.erase K A → hoSession trP.erase K A' → A = A' := by
    intro K A A' h1 h2
    rw [hes_eq] at h1 h2
    obtain ⟨i1, M, g, e, S, h1⟩ := es_of_hoSession h1
    obtain ⟨i2, M', g', e', S', h2⟩ := es_of_hoSession h2
    exact (tuple5_inj (hs_unique hes hl h1 h2)).1
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨K, M, S, e, g, A, rfl, hgf, hk, hku, ⟨-, hho, hkd⟩, hM, hS, hg, hA⟩ := hsec.2.2.2 s rfl
  have hle := prefix_erase_le trP i
  have hho := hoSession_later hle hho
  obtain ⟨l, hl1, hl2⟩ := kdEv_later hle hkd
  obtain ⟨rj, hrj, -, hkdj⟩ := act_inv hinv hj
  obtain ⟨y, hy⟩ := hkdj.2 _ rfl
  obtain ⟨rfl, -⟩ := kdf_inj hy
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := asme_trP hk
  have Hon : ∀ X, LAction.user (Action.Honest X) ∈ ri.actions →
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := fun X hX => ⟨ri, hri, hX⟩
  refine (Classical.em (∃ k, ActionAt trP.erase k (LAction.K (KDF (KDF (KDF K (nh0 K)) MAX) g) : LAction Action))).elim
    (fun ⟨k, hkk⟩ => ?_) (fun hK => .inl hK)
  -- a corrupt `K_AMF`: revealed to the UE, or `K_ASME` is corrupt
  have kamf : ((KDF K (nh0 K)).label trP).IsCorrupt trP.erase → (asmeLabel M K).IsCorrupt trP.erase ∨
      ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K (nh0 K)⟫)) := by
    intro hc
    rcases corrupt_kdf hc with hkdf | hall
    · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
      · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
        rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
        · exact absurd (hrev.1 _ rfl) not_fresh_kdf
        · obtain ⟨S', K', hmem', hx, -, hki', e', hku'⟩ := hrev.2.1 _ rfl
          obtain ⟨rfl, -⟩ := kdf_inj hx
          rcases usage_or_corrupt hkw hku with hu | hc
          · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
            · obtain ⟨rfl, -⟩ := asmeUsage_inj (hu'.symm.trans hu)
              exact .inr ⟨k', rk, hrk, hmem'⟩
            · rw [hlab] at hc; exact .inl hc
          · rw [hlab] at hc; exact .inl hc
        · obtain ⟨S', e', K', -, -, hx, -⟩ := hrev.2.2.1 _ rfl
          exact absurd (kdf_inj hx).2 kdf_ne_pub
        · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
          rcases hx with hx | ⟨hx, -⟩
          · obtain ⟨rfl, hx2⟩ := kdf_inj hx
            obtain ⟨-, hx3⟩ := kdf_inj hx2
            exact absurd (kdf_inj hx3).2 kdf_ne_pub
          · exact absurd (kdf_inj hx).1 (fresh_ne_kdf hk.1)
        · obtain ⟨NH, g', hx, hg', -⟩ := hrev.2.2.2.2.1 _ rfl
          obtain ⟨-, rfl⟩ := kdf_inj hx
          exact absurd hg' not_fresh_kdf
      · simp only [List.cons.injEq] at hcd
        exact absurd hcd.2.1 kdf_ne_pub
    · have hc := hall.1
      rw [hlab] at hc
      exact .inl hc
  have key : (asmeLabel M K).IsCorrupt trP.erase ∨
      (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev g ⟪pub "K_gNB_star", KDF (KDF (KDF K (nh0 K)) MAX) g⟫))) ∨
      (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev A ⟪pub "NH", KDF (KDF K (nh0 K)) MAX⟫))) ∨
      (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K (nh0 K)⟫))) ∨
      scRev trP.erase A := by
    rcases known_kdf hinv hkk with hkdf | hall
    · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
      · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
        rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
        · exact absurd (hrev.1 _ rfl) not_fresh_kdf
        · obtain ⟨S', K', -, hx, -⟩ := hrev.2.1 _ rfl
          rw [(kdf_inj hx).2] at hgf; exact absurd hgf not_fresh_kdf
        · obtain ⟨S', e', K', -, -, hx, -⟩ := hrev.2.2.1 _ rfl
          rw [(kdf_inj hx).2] at hgf; exact absurd hgf max_not_fresh
        · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
          rcases hx with hx | ⟨hx, -⟩
          · rw [(kdf_inj hx).2] at hgf; exact absurd hgf not_fresh_kdf
          · rw [(kdf_inj hx).2] at hgf; exact absurd hgf max_not_fresh
        · obtain ⟨NH, g', hx, -, hmem⟩ := hrev.2.2.2.2.1 _ rfl
          obtain ⟨-, rfl⟩ := kdf_inj hx
          exact .inr (.inl ⟨k', rk, hrk, hmem⟩)
      · simp only [List.cons.injEq] at hcd
        rw [hcd.2.1] at hgf; exact absurd hgf max_not_fresh
    · rcases corrupt_kdf hall.1 with hkdf | hall2
      · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨-, A', hA', hsc⟩
        · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
          rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
          · exact absurd (hrev.1 _ rfl) not_fresh_kdf
          · obtain ⟨S', K', -, hx, -⟩ := hrev.2.1 _ rfl
            exact absurd (kdf_inj hx).2.symm kdf_ne_pub
          · obtain ⟨S', e', K', -, -, hx, hf', -⟩ := hrev.2.2.1 _ rfl
            rw [← (kdf_inj hx).1] at hf'
            exact absurd hf' not_fresh_kdf
          · obtain ⟨K', hf', hx⟩ := hrev.2.2.2.1 _ rfl
            rcases hx with hx | ⟨hx, A', hmem, hA'⟩
            · exact absurd (kdf_inj hx).2.symm kdf_ne_pub
            · obtain rfl := huniq (hoSession_later (prefix_erase_le trP k') hA') hho
              exact .inr (.inr (.inl ⟨k', rk, hrk, hmem⟩))
          · obtain ⟨NH, g', hx, hg', -⟩ := hrev.2.2.2.2.1 _ rfl
            rw [← (kdf_inj hx).2] at hg'
            exact absurd hg' max_not_fresh
        · obtain rfl := huniq hA' hho
          exact .inr (.inr (.inr (.inr hsc)))
      · rcases kamf hall2.1 with h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
  rcases key with (⟨j', hj'⟩ | ⟨j', hj'⟩) | ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨j', hj'⟩
  · exact .inr (.inr (.inr (.inr (.inr ⟨M, j', hj', Hon M hM⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨M, KDF K (nh0 K), K, j', l, l, hl2, hl1, hj', Hon M hM⟩))))
  · exact .inr (.inl ⟨g, k', hk', Hon g hg⟩)
  · exact .inr (.inr (.inl ⟨A, k', hk', Hon A hA⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, KDF K (nh0 K), k', l, hl2, hk', Hon S hS⟩)))
  · exact .inr (.inr (.inr (.inr (.inr ⟨A, j', hj', Hon A hA⟩))))

end eps_to_5gs_over_n26_handover
