/-
  Design document §16 (D70, D81): the lemmas `secret_k_amf`, `secret_k_asme`, `secret_k_gnb` and
  `secret_k_enb_star` of
  `examples/wisec21-5G-handover/inter-5G/5GS_to_EPS_over_N26/5G_handover.spthy`, proven with Bob
  DyLean's methodology, without hypotheses.

  The labels:
  * a UE's `K_AMF` is corrupt once revealed to its AMF (`Rev(AMF, <'K_AMF', K>)`); its usage names
    the UE's AMF, SUPI and gNB;
  * a key derivation `KDF(args)` (role `kdf`) is corrupt once `Rev(_, <_, KDF(args)>)` is logged;
    an `NH = KDF(K_ASME, KDF(K_ASME, KDF(K_ASME, 'MAX')))` also once a party that logged
    `NH_SND(NH, <X, _>)` had its channels compromised (the MME sends it to the eNB), and a `K_ASME`
    once the AMF that derived it (its step logs `NH_SND(NH, <AMF, MME>)` and `KeyDerived(<'NH', NH>,
    K_ASME)`) had its channels compromised (it sends `K_ASME` to the MME).
  A message in a secure channel from `A` is publishable once `A`'s channels are compromised. At the
  end, a known key's label is corrupt: a reveal of `K_AMF` to its AMF, a reveal of the derived key
  (by the parties that the usage of `K_AMF` names; the reveals of other derived keys reveal other
  terms), or a compromise of the AMF's channels (the AMF of `K_AMF`'s usage).

  `secret_k_enb_star` (D81): an `NH` is also corrupt once a stored `fr_req` of `K_ASME` with
  `NH = nh0(K_ASME)` was received by a party whose channels are compromised (the MME forwards `NH` to
  the eNB; its obligation knows where the received `fr_req` is stored, `RuleInvP`). At lemma level, a
  stored `fr_req` was sent by the AMF step of its `K_ASME`, which is unique (a fresh `K_AMF`,
  linearity: `frreq_unique`), so its receiver is the handover's MME; or it was injected, and the
  attacker knew `K_ASME`.
-/
import Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvP
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace «5gs_to_eps_over_n26_handover»

#tamarin_proof_traces roles [("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

abbrev KDF (a b : Bytes) : Bytes := KDF(a, b)
abbrev MAX : Bytes := pub "MAX_NAS_COUNT"
/-- The `NH` of a handover with the given `K_ASME`. -/
abbrev nh0 (K : Bytes) : Bytes := KDF K (KDF K (KDF K MAX))

/-- `X`'s secure channels were compromised. -/
def scRev (tr : ExecTrace) (X : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Rev X (pub "secureChannel")))

theorem scRev_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {X : Bytes} (h : scRev tr1 X) : scRev tr2 X :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- The label of a UE's `K_AMF`: corrupt once revealed to its AMF. -/
def amfLabel (A K : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Rev A ⟪pub "K_AMF", K⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The usage of a UE's `K_AMF`: its AMF, SUPI and gNB. -/
def amfUsage (A S g : Bytes) : Usage :=
  { type := "HoAmf", tag := "", data := some (node "pair" [A, node "pair" [S, g]]) }

theorem amfUsage_inj {A S g A' S' g' : Bytes} (h : amfUsage A S g = amfUsage A' S' g') :
    A = A' ∧ S = S' ∧ g = g' := by
  simp only [amfUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

/-- The shape of an `NH`. -/
def nhShape (args : List Bytes) : Prop := ∃ c d, args = [KDF c d, KDF (KDF c d) (KDF (KDF c d) MAX)]

/-- A stored `fr_req` of `K_ASME = Ka` and `NH = n`, received by `B`, whose channels are compromised
    (D81: the MME forwards `NH` to the eNB; no event names `K_ASME`). -/
def fwdRcv (tr : ExecTrace) (Ka n : Bytes) : Prop :=
  ∃ i cid A B id e ncc, (tr.at? i : Option (StE Fact)) =
    some ⟨LFact.user (Fact.RcvS cid A B ⟪pub "fr_req", Ka, id, e, n, ncc⟫)⟩ ∧ scRev tr B

theorem fwdRcv_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {Ka n : Bytes} (h : fwdRcv tr1 Ka n) :
    fwdRcv tr2 Ka n := by
  obtain ⟨i, cid, A, B, id, e, ncc, hi, hB⟩ := h
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, cid, A, B, id, e, ncc, this, scRev_later hle hB⟩

/-- The label of a key derivation. -/
def kdfLabelH (args : List Bytes) : Label where
  IsCorrupt tr := (∃ j X t, ActionAt tr j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) ∨
    (∃ Ka, args = [Ka, KDF Ka (KDF Ka MAX)] ∧ fwdRcv tr Ka (app sig "KDF" args)) ∨
    (∃ j X Y, ActionAt tr j (LAction.user (Action.NH_SND (nh0 (app sig "KDF" args)) ⟪X, Y⟫)) ∧
      ActionAt tr j (LAction.user (Action.KeyDerived ⟪pub "NH", nh0 (app sig "KDF" args)⟫
        (app sig "KDF" args))) ∧ scRev tr X)
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (fun ⟨j, X, t, h⟩ => ⟨j, X, t, actionAt_later hle h⟩) (fun h => h.imp
      (fun ⟨Ka, hs, h⟩ => ⟨Ka, hs, fwdRcv_later hle h⟩)
      (fun ⟨j, X, Y, h, h', hX⟩ => ⟨j, X, Y, actionAt_later hle h, actionAt_later hle h', scRev_later hle hX⟩))

/-- A `ho_cmd` under `Kg` was forwarded by a gNB step: its stored `St_2_gNB` holds `Kg`, and its stored
    `RcvS` holds the `ho_cmd` (D81). -/
def gnbFwd (tr : ExecTrace) (Kg e n a : Bytes) : Prop :=
  ∃ i g A gid, (tr.at? i : Option (StE Fact)) = some ⟨LFact.user (Fact.St_2_gNB g Kg A gid e)⟩ ∧
    ∃ i' cid, (tr.at? i' : Option (StE Fact)) = some ⟨LFact.user (Fact.RcvS cid A g ⟪pub "ho_cmd", gid, n, a⟫)⟩

theorem gnbFwd_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {Kg e n a : Bytes} (h : gnbFwd tr1 Kg e n a) :
    gnbFwd tr2 Kg e n a := by
  obtain ⟨i, g, A, gid, hi, i', cid, hi'⟩ := h
  have h1 := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  have h2 := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i' hle
  rw [hi] at h1
  rw [hi'] at h2
  exact ⟨i, g, A, gid, h1, i', cid, h2⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  encPredK k _ m tr := (∀ K, k = KDF K MAX → ∀ e n a, m = ⟪pub "ho_cmd", e, n, a⟫ → gnbFwd tr.erase k e n a) ∧
    (m = ⟪pub "handover_complete"⟫ → ∃ S e j, ActionAt tr.erase j
      (LAction.user (Action.Running S e ⟪pub "eNB", pub "UE", ⟪pub "K_eNB_star", k⟫⟫)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := kdfLabelH args

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    refine ⟨fun K hK e n a hm => gnbFwd_later (Trace.erase.mono _ _ hle) (h.1 K hK e n a hm), fun hm => ?_⟩
    obtain ⟨S, e, j, hj⟩ := h.2 hm
    exact ⟨S, e, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The parts of channel messages that receivers forward. -/
def pubParts (m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ Ka gid e NH ncc, m = ⟪pub "fr_req", Ka, gid, e, NH, ncc⟫ →
    gid.Publishable tr ∧ (NH = nh0 Ka ∨ (Ka.Publishable tr ∧ NH.Publishable tr))) ∧
  (∀ gid e, m = ⟪pub "ho_req", gid, e⟫ → e.Publishable tr) ∧
  (∀ mid NH ncc, m = ⟪pub "s1_ho_req", mid, NH, ncc⟫ → mid.Publishable tr) ∧
  (∀ gid ncc nas, m = ⟪pub "ho_cmd", gid, ncc, nas⟫ → ncc.Publishable tr ∧ nas.Publishable tr)

/-- A message in a secure channel from `A`: publishable once `A`'s channels are compromised. -/
def chanInv (cid A m : Bytes) (tr : ProofTrace) : Prop :=
  cid.Publishable tr ∧ m.Invariant tr ∧ pubParts m tr ∧
    ∀ tr', tr ≤ tr' → scRev tr'.erase A → m.Publishable tr'

/-- A UE's `K_AMF`: fresh, labelled by its AMF. -/
def amfOk (K A : Bytes) (tr : ProofTrace) : Prop :=
  isFresh K = true ∧ K.Invariant tr ∧ K.label tr = amfLabel A K

theorem amfOk_later {K A : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : amfOk K A tr1) : amfOk K A tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono K tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

/-- An AMF's `K_AMF` with its usage. -/
def amfKey (K A S : Bytes) (tr : ProofTrace) : Prop := amfOk K A tr ∧ ∃ g, K.HasUsage (amfUsage A S g) tr

theorem amfKey_later {K A S : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : amfKey K A S tr1) :
    amfKey K A S tr2 :=
  let ⟨g, hg⟩ := h.2
  ⟨amfOk_later hle h.1, g, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ h.1.2.1) hle hg⟩

/-- The AMF step that derived `K_ASME = KDF(K, '0')` and its `NH`. -/
def kdEv5 (tr : ExecTrace) (K : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.KeyDerived ⟪pub "K_ASME", KDF K (pub "0")⟫ K)) ∧
    ActionAt tr j (LAction.user (Action.KeyDerived ⟪pub "NH", nh0 (KDF K (pub "0"))⟫ (KDF K (pub "0"))))

theorem kdEv5_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {K : Bytes} (h : kdEv5 tr1 K) : kdEv5 tr2 K :=
  let ⟨j, h1, h2⟩ := h; ⟨j, actionAt_later hle h1, actionAt_later hle h2⟩

/-- The MME `M` received `K_ASME = Ka` and `NH` in a stored `fr_req`. -/
def mmeRcv (tr : ExecTrace) (M Ka NH : Bytes) : Prop :=
  ∃ i cid A id e ncc, (tr.at? i : Option (StE Fact)) =
    some ⟨LFact.user (Fact.RcvS cid A M ⟪pub "fr_req", Ka, id, e, NH, ncc⟫)⟩

theorem mmeRcv_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {M Ka NH : Bytes} (h : mmeRcv tr1 M Ka NH) :
    mmeRcv tr2 M Ka NH := by
  obtain ⟨i, cid, A, id, e, ncc, hi⟩ := h
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, cid, A, id, e, ncc, this⟩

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
    | .Ltk_sym_amf A _ d => ∃ K, d = ⟪pub "K_AMF", K⟫ ∧ amfOk K A tr
    | .Ltk_sym_amse A _ S d => ∃ K, d = ⟪pub "K_ASME", KDF K (pub "0")⟫ ∧ isFresh K = true ∧
        K.Invariant tr ∧ ∃ g, K.HasUsage (amfUsage A S g) tr
    | .Session_key S x d =>
        (∃ K A, d = ⟪pub "K_gNB", KDF K MAX⟫ ∧ isFresh K = true ∧ K.Invariant tr ∧
          K.HasUsage (amfUsage A S x) tr) ∨
        (∃ NH, d = ⟪pub "K_eNB_star", KDF NH x⟫ ∧ NH.Invariant tr ∧ x.Invariant tr ∧ isFresh x = true)
    | .Intermediate_key A _ _ d => ∃ K, isFresh K = true ∧ K.Invariant tr ∧ d = ⟪pub "NH", nh0 (KDF K (pub "0"))⟫ ∧
        ∃ S g, K.HasUsage (amfUsage A S g) tr
    | .St_1_UE S K Kg A _ e => amfKey K A S tr ∧ Kg = KDF K MAX ∧ e.Invariant tr
    | .St_1_gNB _ Kg _ gid e => (∃ K, Kg = KDF K MAX ∧ K.Invariant tr) ∧ gid.Publishable tr ∧ e.Publishable tr
    | .St_2_gNB _ Kg _ gid e => (∃ K, Kg = KDF K MAX ∧ K.Invariant tr) ∧ gid.Publishable tr ∧ e.Publishable tr
    | .St_3_gNB _ Kg _ gid e => (∃ K, Kg = KDF K MAX ∧ K.Invariant tr) ∧ gid.Publishable tr ∧ e.Publishable tr
    | .St_1_AMF A K nas S gid => amfKey K A S tr ∧ nas = pub "0" ∧ gid.Publishable tr
    | .St_2_AMF A Ka K nas NH ncc _ _ _ S gid => amfKey K A S tr ∧ Ka = KDF K (pub "0") ∧ nas = pub "0" ∧
        ncc.Publishable tr ∧ gid.Publishable tr ∧ NH = nh0 Ka ∧ kdEv5 tr.erase K
    | .St_3_AMF A Ka K NH S => amfKey K A S tr ∧ Ka = KDF K (pub "0") ∧ NH = nh0 Ka ∧ kdEv5 tr.erase K
    | .St_1_MME M Ka NH ncc _ gid _ _ => ncc.Publishable tr ∧ gid.Publishable tr ∧ mmeRcv tr.erase M Ka NH
    | .St_2_MME M Ka NH ncc _ gid _ _ => ncc.Publishable tr ∧ gid.Publishable tr ∧ mmeRcv tr.erase M Ka NH
    | .St_3_MME M Ka NH => mmeRcv tr.erase M Ka NH
    | .St_2_UE S K Kg Ka Ks A => amfKey K A S tr ∧ Kg = KDF K MAX ∧ ∃ e, Ks = KDF (nh0 Ka) e
    | .St_1_eNB e Ks _ _ _ _ => (∃ NH, Ks = KDF NH e) ∧ isFresh e = true
    | .St_2_eNB e Ks => (∃ NH, Ks = KDF NH e) ∧ isFresh e = true
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have hch : ∀ {cid A m : Bytes}, chanInv cid A m tr1 → chanInv cid A m tr2 := by
      intro cid A m ⟨hc, hm, ⟨p1, p2, p3, p4⟩, hr⟩
      have hp : ∀ {x : Bytes}, x.Publishable tr1 → x.Publishable tr2 := fun h => Bytes.Publishable.mono_fast _ _ _ hle h
      refine ⟨hp hc, Bytes.Invariant.mono_fast _ _ _ hle hm,
        ⟨fun Ka gid e NH ncc he => ?_, fun gid e he => hp (p2 gid e he), fun mid NH ncc he => hp (p3 mid NH ncc he),
         fun gid ncc nas he => (p4 gid ncc nas he).imp hp hp⟩,
        fun tr' h2 hs => hr tr' (Trace.le_trans _ _ _ hle h2) hs⟩
      obtain ⟨h1, h2⟩ := p1 Ka gid e NH ncc he
      exact ⟨hp h1, h2.imp id (fun h => ⟨hp h.1, hp h.2⟩)⟩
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
    | Ltk_sym_amf A S d => obtain ⟨K, hd, hk⟩ := h; exact ⟨K, hd, amfOk_later hle hk⟩
    | Ltk_sym_amse A M S d =>
      obtain ⟨K, hd, hf, hk, g, hku⟩ := h; exact ⟨K, hd, hf, hi hk, g, hu hk hku⟩
    | Session_key S x d =>
      rcases h with ⟨K, A, hd, hf, hk, hku⟩ | ⟨NH, hd, hn, hx, hf⟩
      · exact .inl ⟨K, A, hd, hf, hi hk, hu hk hku⟩
      · exact .inr ⟨NH, hd, hi hn, hi hx, hf⟩
    | Intermediate_key A M e d =>
      obtain ⟨K, hf, hk, hd, S, g, hku⟩ := h; exact ⟨K, hf, hi hk, hd, S, g, hu hk hku⟩
    | St_1_UE S K Kg A g e => exact ⟨amfKey_later hle h.1, h.2.1, hi h.2.2⟩
    | St_1_gNB g Kg A gid e =>
      obtain ⟨⟨K, hkg, hk⟩, hgid, he⟩ := h; exact ⟨⟨K, hkg, hi hk⟩, hp hgid, hp he⟩
    | St_2_gNB g Kg A gid e =>
      obtain ⟨⟨K, hkg, hk⟩, hgid, he⟩ := h; exact ⟨⟨K, hkg, hi hk⟩, hp hgid, hp he⟩
    | St_3_gNB g Kg A gid e =>
      obtain ⟨⟨K, hkg, hk⟩, hgid, he⟩ := h; exact ⟨⟨K, hkg, hi hk⟩, hp hgid, hp he⟩
    | St_1_AMF A K nas S gid => exact ⟨amfKey_later hle h.1, h.2.1, hp h.2.2⟩
    | St_2_AMF A Ka K nas NH ncc M e g S gid =>
      obtain ⟨hk, hka, hnas, hncc, hgid, hnh, hkd⟩ := h
      exact ⟨amfKey_later hle hk, hka, hnas, hp hncc, hp hgid, hnh, kdEv5_later (Trace.erase.mono _ _ hle) hkd⟩
    | St_3_AMF A Ka K NH S =>
      exact ⟨amfKey_later hle h.1, h.2.1, h.2.2.1, kdEv5_later (Trace.erase.mono _ _ hle) h.2.2.2⟩
    | St_1_MME M Ka NH ncc A gid e mid => exact ⟨hp h.1, hp h.2.1, mmeRcv_later (Trace.erase.mono _ _ hle) h.2.2⟩
    | St_2_MME M Ka NH ncc A gid e mid => exact ⟨hp h.1, hp h.2.1, mmeRcv_later (Trace.erase.mono _ _ hle) h.2.2⟩
    | St_2_UE S K Kg Ka Ks A => exact ⟨amfKey_later hle h.1, h.2.1, h.2.2⟩
    | Handover_Session _ _ => trivial
    | St_1_eNB _ _ _ _ _ _ => exact h
    | St_2_eNB _ _ => exact h
    | St_3_MME M Ka NH => exact mmeRcv_later (Trace.erase.mono _ _ hle) h

/-- What a reveal reveals. -/
def revInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ x, d = ⟪pub "K_AMF", x⟫ → isFresh x = true) ∧
  (∀ x, d = ⟪pub "K_ASME", x⟫ → ∃ A K S g, LAction.user (Action.Rev A d) ∈ acts ∧ x = KDF K (pub "0") ∧
    isFresh K = true ∧ K.Invariant tr ∧ K.HasUsage (amfUsage A S g) tr) ∧
  (∀ x, d = ⟪pub "K_gNB", x⟫ → ∃ S g K A, LAction.user (Action.Rev S d) ∈ acts ∧ x = KDF K MAX ∧
    isFresh K = true ∧ K.Invariant tr ∧ K.HasUsage (amfUsage A S g) tr) ∧
  (∀ x, d = ⟪pub "K_eNB_star", x⟫ → ∃ NH e, x = KDF NH e ∧ isFresh e = true ∧
    LAction.user (Action.Rev e d) ∈ acts) ∧
  (∀ x, d = ⟪pub "NH", x⟫ → ∃ K, isFresh K = true ∧ x = nh0 (KDF K (pub "0")) ∧
    ∃ A S g, LAction.user (Action.Rev A d) ∈ acts ∧ K.Invariant tr ∧ K.HasUsage (amfUsage A S g) tr) ∧
  (∀ t x, d = ⟪t, x⟫ → t = pub "K_AMF" ∨ t = pub "K_ASME" ∨ t = pub "K_gNB" ∨ t = pub "K_eNB_star" ∨
    t = pub "NH")

/-- What a key derivation derived. -/
def kdInv (d k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ x, d = ⟪pub "K_ASME", x⟫ → ∃ y, x = KDF k y) ∧
  (∀ x, d = ⟪pub "K_gNB", x⟫ → ∃ y, x = KDF k y) ∧
  (∀ n, d = ⟪pub "NH", n⟫ → ∃ K A S g, k = KDF K (pub "0") ∧ K.Invariant tr ∧
    K.HasUsage (amfUsage A S g) tr ∧ ∀ X Y, LAction.user (Action.NH_SND n ⟪X, Y⟫) ∈ acts → X = A) ∧
  (∀ x, d = ⟪pub "K_eNB_star", x⟫ → ∃ y, x = KDF k y)

/-- A handover's secrets: their labels and usages, with its honest parties. -/
def secInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ K, d = ⟪pub "K_AMF", K⟫ → ∃ A, amfOk K A tr ∧ LAction.user (Action.Honest A) ∈ acts) ∧
  (∀ q, d = ⟪pub "K_ASME", q⟫ → ∃ K A S g, q = KDF K (pub "0") ∧ amfOk K A tr ∧
    K.HasUsage (amfUsage A S g) tr ∧ LAction.user (Action.Honest A) ∈ acts) ∧
  (∀ r, d = ⟪pub "K_gNB", r⟫ → ∃ K A S g, r = KDF K MAX ∧ amfOk K A tr ∧
    K.HasUsage (amfUsage A S g) tr ∧ LAction.user (Action.Honest A) ∈ acts ∧ LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ s, d = ⟪pub "K_eNB_star", s⟫ → ∃ K A S g e M, s = KDF (nh0 (KDF K (pub "0"))) e ∧ isFresh e = true ∧
    amfOk K A tr ∧ K.HasUsage (amfUsage A S g) tr ∧ mmeRcv tr.erase M (KDF K (pub "0")) (nh0 (KDF K (pub "0"))) ∧
    kdEv5 tr.erase K ∧ LAction.user (Action.Honest A) ∈ acts ∧ LAction.user (Action.Honest e) ∈ acts ∧
    LAction.user (Action.Honest M) ∈ acts)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev _ d => revInv d acts tr
    | .KeyDerived d k => kdInv d k acts tr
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

theorem fresh_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage Usage.nothing tr) :
    x.Publishable tr := ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

/-- A publishable message in a secure channel. -/
theorem chan_pub {cid A m : Bytes} {tr : ProofTrace} (hc : cid.Publishable tr) (hm : m.Publishable tr) :
    chanInv cid A m tr := by
  refine ⟨hc, hm.1, ⟨?_, ?_, ?_, ?_⟩, fun tr' hle _ => Bytes.Publishable.mono_fast _ _ _ hle hm⟩
  · intro Ka gid e NH ncc he; subst he
    have := tuple_args_publishable sig_known rfl hm (by simp)
    exact ⟨this gid (by simp), .inr ⟨this Ka (by simp), this NH (by simp)⟩⟩
  · intro gid e he; subst he; exact tuple_args_publishable sig_known rfl hm (by simp) e (by simp)
  · intro mid NH ncc he; subst he; exact tuple_args_publishable sig_known rfl hm (by simp) mid (by simp)
  · intro gid ncc nas he; subst he
    have := tuple_args_publishable sig_known rfl hm (by simp)
    exact ⟨this ncc (by simp), this nas (by simp)⟩

/-- A channel compromise reveals nothing that `revInv` speaks about. -/
theorem revInv_sc {acts : List (LAction Action)} {tr : ProofTrace} : revInv (pub "secureChannel") acts tr :=
  ⟨fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim, fun _ _ h => (pair_ne_pub h.symm).elim⟩


/-- An encryption of a publishable message is publishable (under any key). -/
theorem senc_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Invariant tr)
    (hp : AppPreds.encPredK k (k.usage tr) m tr) : senc(m, k).Publishable tr := by
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, hp⟩)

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

/-- The labels and usages of a UE's fresh values: its gNB's UE id, and `K_AMF`. -/
def ueL (A S g : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then noL else (fun v => amfLabel A v, amfUsage A S g)

/-- A key derivation's tag is none of those that `kdInv` speaks about. -/
theorem kdInv_enbs {k y : Bytes} {acts : List (LAction Action)} {tr : ProofTrace} :
    kdInv ⟪pub "K_eNB_star", KDF k y⟫ k acts tr :=
  ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
    fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun x h => ⟨y, (pair_inj' h).2.symm⟩⟩

theorem initUE_ok : RuleInvF init_UE (fun σ i => ueL σ.AMF_ID σ.SUPI σ.gNB_ID i) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have he := hprems (Prem.persistent (LFact.user (Fact.ENB σ.eNB_ID))) (by simp [init_UE])
  simp only [Prem.fact, stateInv_user] at he
  have he : σ.eNB_ID.Publishable tr := he
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = Label.pub ∧ fr[0].HasUsage Usage.nothing tr := hfr 0 (by decide)
  have h1 : fr[1].Invariant tr ∧ fr[1].label tr = amfLabel σ.AMF_ID fr[1] ∧
      fr[1].HasUsage (amfUsage σ.AMF_ID σ.SUPI σ.gNB_ID) tr := hfr 1 (by decide)
  have hf1 : isFresh fr[1] = true := (hfresh 1 (by decide)).1
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [init_UE]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun x h => ⟨MAX, (pair_inj' h).2.symm⟩,
        fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim⟩
  have h0' := fresh_pub (lift3 hle h0)
  have h1' := lift3 hle h1
  have hk : amfOk fr[1] σ.AMF_ID tr' := ⟨hf1, h1'.1, h1'.2.1⟩
  have he' := Bytes.Publishable.mono_fast _ _ _ hle he
  intro c hc
  simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fr[1], rfl, hk⟩
  · exact .inl ⟨fr[1], σ.AMF_ID, rfl, hf1, h1'.1, h1'.2.2⟩
  · exact ⟨⟨hk, σ.gNB_ID, h1'.2.2⟩, rfl, he'.1⟩
  · exact ⟨⟨fr[1], rfl, h1'.1⟩, h0', he'⟩
  · exact ⟨⟨hk, σ.gNB_ID, h1'.2.2⟩, rfl, h0'⟩⟩

theorem revAmf_ok : RuleInvF reveal_k_amf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym_amf σ.AMF_ID σ.SUPI
    ⟪pub "K_AMF", σ.K_AMF⟫))) (by simp [reveal_k_amf])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hd, hk⟩ := (h1 : ∃ K, ⟪pub "K_AMF", σ.K_AMF⟫ = ⟪pub "K_AMF", K⟫ ∧ amfOk K σ.AMF_ID tr)
  obtain ⟨-, rfl⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_AMF", σ.K_AMF⟫ ((reveal_k_amf.actions σ fr).map LAction.user) tr :=
    ⟨fun K' h => by obtain ⟨-, rfl⟩ := pair_inj' h; exact hk.1,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inl (pair_inj' h).1.symm⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_amf], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_amf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_amf, List.mem_singleton] at ho
    subst ho
    have hk' := amfOk_later hle hk
    exact ⟨hk'.2.1, by
      rw [hk'.2.2]; intro T hT _
      exact ⟨tr.length, actionAt_later hT (actionAt_of_loggedAt hlog (by simp [reveal_k_amf]))⟩⟩⟩

theorem revAsme_ok : RuleInvF reveal_k_asme (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym_amse σ.AMF_ID σ.MME_ID σ.SUPI
    ⟪pub "K_ASME", σ.K_ASME⟫))) (by simp [reveal_k_asme])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hd, hf, hk, g, hku⟩ := (h1 : ∃ K, ⟪pub "K_ASME", σ.K_ASME⟫ =
    ⟪pub "K_ASME", KDF K (pub "0")⟫ ∧ isFresh K = true ∧ K.Invariant tr ∧
    ∃ g, K.HasUsage (amfUsage σ.AMF_ID σ.SUPI g) tr)
  obtain ⟨-, hka⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_ASME", σ.K_ASME⟫ ((reveal_k_asme.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨σ.AMF_ID, K, σ.SUPI, g, by simp [reveal_k_asme], hka, hf, hk, hku⟩,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ _ h => .inr (.inl (pair_inj' h).1.symm)⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_asme], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_asme, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_asme, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
    have hact : ActionAt tr'.erase tr.length (LAction.user (Action.Rev σ.AMF_ID ⟪pub "K_ASME", σ.K_ASME⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_k_asme])
    rw [hka] at hact ⊢
    exact kdf_rev_pub (kdf_Inv hk' (pub_publishable _ _).1) ⟨tr.length, _, _, hact⟩⟩

theorem revGnb_ok : RuleInvF reveal_k_gnb (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.gNB_ID
    ⟪pub "K_gNB", σ.K_gNB⟫))) (by simp [reveal_k_gnb])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, A, hd, hf, hk, hku⟩ : ∃ K A, ⟪pub "K_gNB", σ.K_gNB⟫ = ⟪pub "K_gNB", KDF K MAX⟫ ∧
      isFresh K = true ∧ K.Invariant tr ∧ K.HasUsage (amfUsage A σ.SUPI σ.gNB_ID) tr := by
    rcases (h1 : _ ∨ _) with h | ⟨NH, hd, -⟩
    · exact h
    · exact (pub_ne (by decide) (pair_inj' hd).1).elim
  obtain ⟨-, hkg⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_gNB", σ.K_gNB⟫ ((reveal_k_gnb.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨σ.SUPI, σ.gNB_ID, K, A, by simp [reveal_k_gnb], hkg, hf, hk, hku⟩,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inr (.inr (.inl (pair_inj' h).1.symm))⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_gnb], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_gnb, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
    have hact : ActionAt tr'.erase tr.length (LAction.user (Action.Rev σ.SUPI ⟪pub "K_gNB", σ.K_gNB⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_k_gnb])
    rw [hkg] at hact ⊢
    exact kdf_rev_pub (kdf_Inv hk' (pub_publishable _ _).1) ⟨tr.length, _, _, hact⟩⟩

theorem revEnb_ok : RuleInvF reveal_k_enb_star (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.eNB_ID
    ⟪pub "K_eNB_star", σ.K_eNB_star⟫))) (by simp [reveal_k_enb_star])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨NH, hd, hn, hei, hef⟩ : ∃ NH, ⟪pub "K_eNB_star", σ.K_eNB_star⟫ =
      ⟪pub "K_eNB_star", KDF NH σ.eNB_ID⟫ ∧ NH.Invariant tr ∧ σ.eNB_ID.Invariant tr ∧
      isFresh σ.eNB_ID = true := by
    rcases (h1 : _ ∨ _) with ⟨K, A, hd, -⟩ | h
    · exact (pub_ne (by decide) (pair_inj' hd).1).elim
    · exact h
  obtain ⟨-, hke⟩ := pair_inj' hd
  have hri : revInv ⟪pub "K_eNB_star", σ.K_eNB_star⟫
      ((reveal_k_enb_star.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨NH, σ.eNB_ID, hke, hef, by simp [reveal_k_enb_star]⟩,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ _ h => .inr (.inr (.inr (.inl (pair_inj' h).1.symm)))⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_k_enb_star], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_k_enb_star, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hri
  · intro o ho
    simp only [reveal_k_enb_star, List.mem_singleton] at ho
    subst ho
    have hact : ActionAt tr'.erase tr.length
        (LAction.user (Action.Rev σ.SUPI ⟪pub "K_eNB_star", σ.K_eNB_star⟫)) :=
      actionAt_of_loggedAt hlog (by simp [reveal_k_enb_star])
    rw [hke] at hact ⊢
    exact kdf_rev_pub (kdf_Inv (Bytes.Invariant.mono_fast _ _ _ hle hn) (Bytes.Invariant.mono_fast _ _ _ hle hei))
      ⟨tr.length, _, _, hact⟩⟩

theorem revNh_ok : RuleInvF reveal_nh (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Intermediate_key σ.AMF_ID σ.MME_ID σ.eNB_ID
    ⟪pub "NH", σ.NH⟫))) (by simp [reveal_nh])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨K, hf, hk, hd, S, g, hku⟩ := (h1 : ∃ K, isFresh K = true ∧ K.Invariant tr ∧
    ⟪pub "NH", σ.NH⟫ = ⟪pub "NH", nh0 (KDF K (pub "0"))⟫ ∧ ∃ S g, K.HasUsage (amfUsage σ.AMF_ID S g) tr)
  obtain ⟨-, hnh⟩ := pair_inj' hd
  have hri : revInv ⟪pub "NH", σ.NH⟫ ((reveal_nh.actions σ fr).map LAction.user) tr :=
    ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
     fun x h => by
       obtain ⟨-, rfl⟩ := pair_inj' h
       exact ⟨K, hf, hnh, σ.AMF_ID, S, g, by simp [reveal_nh], hk, hku⟩,
     fun _ _ h => .inr (.inr (.inr (.inr (pair_inj' h).1.symm)))⟩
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
    rw [hnh] at hact ⊢
    exact kdf_rev_pub (nh0_Inv (kdf_Inv hk' (pub_publishable _ _).1)) ⟨tr.length, _, _, hact⟩⟩

theorem gnbSnd_ok : RuleInvF gnb_snd_ho_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_gNB σ.gNB_ID σ.K_gNB σ.AMF_ID σ.gNB_UE_ID σ.eNB_ID)))
    (by simp [gnb_snd_ho_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.gNB_ID σ.AMF_ID))) (by simp [gnb_snd_ho_req])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h2 : σ.cid_N2.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, gnb_snd_ho_req], fun tr' hle _ _ => ⟨?_, by simp [gnb_snd_ho_req]⟩⟩
  intro c hc
  simp only [gnb_snd_ho_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact FactInv.inv_later (Fact.St_2_gNB σ.gNB_ID σ.K_gNB σ.AMF_ID σ.gNB_UE_ID σ.eNB_ID) _ _ hle h1
  · obtain ⟨-, hgid, he⟩ := (h1 : (∃ K, _) ∧ _ ∧ _)
    exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hgid, he⟩)))⟩

theorem union_pub {tr : ProofTrace} : union(pub "1", pub "1").Publishable tr :=
  app_publishable sig_known _ _ (by simp [pub_publishable])

theorem amfRcv_ok : RuleInvF amf_rcv_ho_req_snd_fr_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_AMF σ.AMF_ID σ.K_AMF σ.NAS_COUNT σ.SUPI σ.gNB_UE_ID)))
    (by simp [amf_rcv_ho_req_snd_fr_req])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N26 σ.cid_N26 σ.AMF_ID σ.MME_ID)))
    (by simp [amf_rcv_ho_req_snd_fr_req])
  have h4 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_N2 σ.gNB_ID σ.AMF_ID
    ⟪pub "ho_req", σ.gNB_UE_ID, σ.eNB_ID⟫))) (by simp [amf_rcv_ho_req_snd_fr_req])
  simp only [Prem.fact, stateInv_user] at h1 h3 h4
  obtain ⟨⟨hk, g, hku⟩, hnas, hgid⟩ := (h1 : amfKey σ.K_AMF σ.AMF_ID σ.SUPI tr ∧ _ ∧ _)
  have h3 : σ.cid_N26.Publishable tr := h3
  have he : σ.eNB_ID.Publishable tr := (h4 : chanInv _ _ _ _).2.2.1.2.1 _ _ rfl
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [amf_rcv_ho_req_snd_fr_req]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [amf_rcv_ho_req_snd_fr_req, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · exact ⟨fun x h => ⟨σ.NAS_COUNT, (pair_inj' h).2.symm⟩, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
        fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim⟩
    · refine ⟨fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim, fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim,
        fun n h => ⟨σ.K_AMF, σ.AMF_ID, σ.SUPI, g, by (try dsimp only [amf_rcv_ho_req_snd_fr_req.K_ASME, amf_rcv_ho_req_snd_fr_req.K_eNB, amf_rcv_ho_req_snd_fr_req.NCC, amf_rcv_ho_req_snd_fr_req.NH, amf_rcv_ho_req_snd_fr_req.msgIn, amf_rcv_ho_req_snd_fr_req.msgOut]; rw [hnas]), hk.2.1, hku, fun X Y hm => ?_⟩,
        fun _ h => (pub_ne (by decide) (pair_inj' h).1).elim⟩
      simp only [amf_rcv_ho_req_snd_fr_req, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        LAction.user.injEq, Action.NH_SND.injEq, reduceCtorEq, or_false] at hm
      exact (pair_inj' hm.2).1
  have hk' := amfOk_later hle hk
  have hku' := Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hk.2.1) hle hku
  have hgid' := Bytes.Publishable.mono_fast _ _ _ hle hgid
  have he' := Bytes.Publishable.mono_fast _ _ _ hle he
  have hka : (KDF σ.K_AMF σ.NAS_COUNT).Invariant tr' := by rw [hnas]; exact kdf_Inv hk'.2.1 (pub_publishable _ _).1
  have hkd5 : kdEv5 tr'.erase σ.K_AMF := by
    have e1 := actionAt_of_loggedAt hlog (a := Action.KeyDerived ⟪pub "K_ASME", KDF σ.K_AMF σ.NAS_COUNT⟫ σ.K_AMF)
      (by simp [amf_rcv_ho_req_snd_fr_req])
    have e2 := actionAt_of_loggedAt hlog
      (a := Action.KeyDerived ⟪pub "NH", nh0 (KDF σ.K_AMF σ.NAS_COUNT)⟫ (KDF σ.K_AMF σ.NAS_COUNT))
      (by simp [amf_rcv_ho_req_snd_fr_req])
    rw [hnas] at e1 e2
    exact ⟨tr.length, e1, e2⟩
  intro c hc
  simp only [amf_rcv_ho_req_snd_fr_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨hk', g, hku'⟩, by (try dsimp only [amf_rcv_ho_req_snd_fr_req.K_ASME, amf_rcv_ho_req_snd_fr_req.K_eNB, amf_rcv_ho_req_snd_fr_req.NCC, amf_rcv_ho_req_snd_fr_req.NH, amf_rcv_ho_req_snd_fr_req.msgIn, amf_rcv_ho_req_snd_fr_req.msgOut]; rw [hnas]), hnas, union_pub, hgid', rfl, hkd5⟩
  · trivial
  · (try dsimp only [amf_rcv_ho_req_snd_fr_req.K_ASME, amf_rcv_ho_req_snd_fr_req.K_eNB, amf_rcv_ho_req_snd_fr_req.NCC, amf_rcv_ho_req_snd_fr_req.NH, amf_rcv_ho_req_snd_fr_req.msgIn, amf_rcv_ho_req_snd_fr_req.msgOut]; rw [hnas]); exact ⟨σ.K_AMF, rfl, hk.1, hk'.2.1, g, hku'⟩
  · (try dsimp only [amf_rcv_ho_req_snd_fr_req.K_ASME, amf_rcv_ho_req_snd_fr_req.K_eNB, amf_rcv_ho_req_snd_fr_req.NCC, amf_rcv_ho_req_snd_fr_req.NH, amf_rcv_ho_req_snd_fr_req.msgIn, amf_rcv_ho_req_snd_fr_req.msgOut]; rw [hnas]); exact ⟨σ.K_AMF, hk.1, hk'.2.1, rfl, σ.SUPI, g, hku'⟩
  · refine ⟨Bytes.Publishable.mono_fast _ _ _ hle h3, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable _ _).1, hka, hgid'.1, he'.1, nh0_Inv hka, union_pub.1⟩)
    · intro Ka gid e NH ncc hm
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq] at this
      obtain ⟨-, rfl, rfl, -, rfl, -⟩ := this
      exact ⟨hgid', .inl rfl⟩
    · intro gid e hm; exact (tag_ne (by decide) hm).elim
    · intro mid NH ncc hm; exact (tag_ne (by decide) hm).elim
    · intro gid ncc nas hm; exact (tag_ne (by decide) hm).elim
    · intro tr2 hle2 hsc
      have hkap : (KDF σ.K_AMF σ.NAS_COUNT).Publishable tr2 := by
        refine ⟨Bytes.Invariant.mono_fast _ _ _ hle2 hka, ?_⟩
        show (KDF(σ.K_AMF, σ.NAS_COUNT).label tr2).CanFlow Label.pub tr2.erase
        rw [ek [σ.K_AMF, σ.NAS_COUNT], node_label_kdf kdf_role (by decide)]
        intro T hT _
        simp only [Label.isCorrupt_join]
        refine .inl (.inr (.inr ⟨tr.length, σ.AMF_ID, σ.MME_ID, ?_, ?_, scRev_later hT hsc⟩))
        · exact actionAt_later hT (actionAt_later (Trace.erase.mono _ _ hle2)
            (actionAt_of_loggedAt hlog (by simp [amf_rcv_ho_req_snd_fr_req])))
        · exact actionAt_later hT (actionAt_later (Trace.erase.mono _ _ hle2)
            (actionAt_of_loggedAt hlog (by simp [amf_rcv_ho_req_snd_fr_req])))
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hkap, Bytes.Publishable.mono_fast _ _ _ hle2 hgid',
          Bytes.Publishable.mono_fast _ _ _ hle2 he', nh0_pub hkap, union_pub⟩)⟩

theorem mmeRcv_ok : RuleInvP mme_rcv_fr_req_snd_s1_ho_req (fun _ _ => (noL.1, fun _ => noL.2)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hlen hprems hst
  obtain ⟨hh, hmem⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.RcvS σ.cid_N26 σ.AMF_ID σ.MME_ID
    ⟪pub "fr_req", σ.K_ASME, σ.gNB_UE_ID, σ.eNB_ID, σ.NH, σ.NCC⟫))) (by simp [mme_rcv_fr_req_snd_s1_ho_req])
  have hst0 : (tr.erase.at? hh : Option (StE Fact)) = some ⟨LFact.user (Fact.RcvS σ.cid_N26 σ.AMF_ID σ.MME_ID
    ⟪pub "fr_req", σ.K_ASME, σ.gNB_UE_ID, σ.eNB_ID, σ.NH, σ.NCC⟫)⟩ := hst _ hmem
  have hstL : ∀ {T : ExecTrace}, tr.erase ≤ T → (T.at? hh : Option (StE Fact)) = some ⟨LFact.user (Fact.RcvS
      σ.cid_N26 σ.AMF_ID σ.MME_ID ⟪pub "fr_req", σ.K_ASME, σ.gNB_UE_ID, σ.eNB_ID, σ.NH, σ.NCC⟫)⟩ := by
    intro T hT
    have := Trace.at?.mono (EntryT := StE Fact) _ _ hh hT
    rw [hst0] at this
    exact this
  have h3 := hprems (Prem.persistent (LFact.user (Fact.S1 σ.cid_S1 σ.eNB_ID σ.MME_ID)))
    (by simp [mme_rcv_fr_req_snd_s1_ho_req])
  have h4 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_N26 σ.AMF_ID σ.MME_ID
    ⟪pub "fr_req", σ.K_ASME, σ.gNB_UE_ID, σ.eNB_ID, σ.NH, σ.NCC⟫)))
    (by simp [mme_rcv_fr_req_snd_s1_ho_req])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [mme_rcv_fr_req_snd_s1_ho_req])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h3 h4 h5
  have h3 : σ.cid_S1.Publishable tr := h3
  have h4 : chanInv _ _ _ tr := h4
  obtain ⟨hgid, hnh⟩ := h4.2.2.1.1 _ _ _ _ _ rfl
  have hnhi : σ.NH.Invariant tr := tuple_args_Invariant sig_known rfl h4.2.1 σ.NH (by simp)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, mme_rcv_fr_req_snd_s1_ho_req, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · have h0' := Bytes.Publishable.mono_fast _ _ _ hle h0
    have h5' := Bytes.Publishable.mono_fast _ _ _ hle h5
    intro c hc
    simp only [mme_rcv_fr_req_snd_s1_ho_req, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h5', Bytes.Publishable.mono_fast _ _ _ hle hgid,
        hh, σ.cid_N26, σ.AMF_ID, σ.gNB_UE_ID, σ.eNB_ID, σ.NCC, hstL (Trace.erase.mono _ _ hle)⟩
    · refine ⟨Bytes.Publishable.mono_fast _ _ _ hle h3, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact tuple_Invariant sig_known rfl (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨(pub_publishable _ _).1, h0'.1, Bytes.Invariant.mono_fast _ _ _ hle hnhi, h5'.1⟩)
      · intro Ka gid e NH ncc hm; exact (tag_ne (by decide) hm).elim
      · intro gid e hm; exact (tag_ne (by decide) hm).elim
      · intro mid NH ncc hm
        have := tuple_inj sig_known rfl (by simp) hm
        simp only [List.cons.injEq] at this
        rw [← this.2.1]; exact h0'
      · intro gid ncc nas hm; exact (tag_ne (by decide) hm).elim
      · intro tr2 hle2 hsc
        have hnhp : σ.NH.Publishable tr2 := by
          rcases hnh with hnh0 | ⟨-, hp⟩
          · refine ⟨Bytes.Invariant.mono_fast _ _ _ (Trace.le_trans _ _ _ hle hle2) hnhi, ?_⟩
            have hfw : fwdRcv tr2.erase σ.K_ASME σ.NH :=
              ⟨hh, σ.cid_N26, σ.AMF_ID, σ.MME_ID, σ.gNB_UE_ID, σ.eNB_ID, σ.NCC,
                hstL (Trace.erase.mono _ _ (Trace.le_trans _ _ _ hle hle2)), hsc⟩
            rw [hnh0] at hfw ⊢
            show (KDF(σ.K_ASME, KDF σ.K_ASME (KDF σ.K_ASME MAX)).label tr2).CanFlow Label.pub tr2.erase
            rw [ek [σ.K_ASME, KDF σ.K_ASME (KDF σ.K_ASME MAX)], node_label_kdf kdf_role (by decide)]
            intro T hT _
            simp only [Label.isCorrupt_join]
            exact .inl (.inr (.inl ⟨σ.K_ASME, rfl, fwdRcv_later hT hfw⟩))
          · exact Bytes.Publishable.mono_fast _ _ _ (Trace.le_trans _ _ _ hle hle2) hp
        exact tuple_pub (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨pub_publishable _ _, Bytes.Publishable.mono_fast _ _ _ hle2 h0', hnhp,
            Bytes.Publishable.mono_fast _ _ _ hle2 h5'⟩)
  · intro o ho
    simp only [mme_rcv_fr_req_snd_s1_ho_req, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle h0⟩

theorem enbRcv_ok : RuleInvF enb_rcv_s1_ho_req_snd_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.ENB σ.eNB_ID))) (by simp [enb_rcv_s1_ho_req_snd_ack])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.S1 σ.cid_S1 σ.eNB_ID σ.MME_ID)))
    (by simp [enb_rcv_s1_ho_req_snd_ack])
  have h4 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_S1 σ.MME_ID σ.eNB_ID
    ⟪pub "s1_ho_req", σ.MME_UE_S1AP_ID, σ.NH, σ.NCC⟫))) (by simp [enb_rcv_s1_ho_req_snd_ack])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [enb_rcv_s1_ho_req_snd_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h4 h5
  have h1 : σ.eNB_ID.Publishable tr := h1
  have h2 : σ.cid_S1.Publishable tr := h2
  have h4 : chanInv σ.cid_S1 σ.MME_ID ⟪pub "s1_ho_req", σ.MME_UE_S1AP_ID, σ.NH, σ.NCC⟫ tr := h4
  have hmid := h4.2.2.1.2.2.1 _ _ _ rfl
  have hnh : σ.NH.Invariant tr := tuple_args_Invariant sig_known rfl h4.2.1 σ.NH (by simp)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [enb_rcv_s1_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · trivial
    · exact kdInv_enbs
  · intro c hc
    simp only [enb_rcv_s1_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨⟨σ.NH, rfl⟩, hwf.1⟩
    · exact .inr ⟨σ.NH, rfl, Bytes.Invariant.mono_fast _ _ _ hle hnh, (Bytes.Publishable.mono_fast _ _ _ hle h1).1,
        hwf.1⟩
    · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (Bytes.Publishable.mono_fast _ _ _ hle
        (tuple_pub (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨pub_publishable _ _, hmid, h0, h5⟩)))
  · intro o ho
    simp only [enb_rcv_s1_ho_req_snd_ack, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle h0⟩

theorem mmeAck_ok : RuleInvF mme_rcv_ack_snd_fr_res (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_MME σ.MME_ID σ.K_ASME σ.NH σ.NCC σ.AMF_ID σ.gNB_UE_ID
    σ.eNB_ID σ.MME_UE_S1AP_ID))) (by simp [mme_rcv_ack_snd_fr_res])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N26 σ.cid_N26 σ.AMF_ID σ.MME_ID)))
    (by simp [mme_rcv_ack_snd_fr_res])
  simp only [Prem.fact, stateInv_user] at h1 h3
  obtain ⟨hncc, hgid, hmr⟩ := (h1 : σ.NCC.Publishable tr ∧ σ.gNB_UE_ID.Publishable tr ∧
    mmeRcv tr.erase σ.MME_ID σ.K_ASME σ.NH)
  have h3 : σ.cid_N26.Publishable tr := h3
  refine ⟨by simp [eventInv_mkInstance, mme_rcv_ack_snd_fr_res], fun tr' hle _ _ =>
    ⟨?_, by simp [mme_rcv_ack_snd_fr_res]⟩⟩
  intro c hc
  simp only [mme_rcv_ack_snd_fr_res, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hncc, Bytes.Publishable.mono_fast _ _ _ hle hgid,
      mmeRcv_later (Trace.erase.mono _ _ hle) hmr⟩
  · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h3) (Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hgid, hncc⟩)))⟩

theorem amfRes_ok : RuleInvF amf_rcv_fr_res_snd_ho_cmd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_AMF σ.AMF_ID σ.K_ASME σ.K_AMF σ.NAS_COUNT σ.NH σ.NCC
    σ.MME_ID σ.eNB_ID σ.gNB_ID σ.SUPI σ.gNB_UE_ID))) (by simp [amf_rcv_fr_res_snd_ho_cmd])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.gNB_ID σ.AMF_ID)))
    (by simp [amf_rcv_fr_res_snd_ho_cmd])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hk, hka, hnas, hncc, hgid, hnh, hkd⟩ := (h1 : amfKey σ.K_AMF σ.AMF_ID σ.SUPI tr ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  have h2 : σ.cid_N2.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, amf_rcv_fr_res_snd_ho_cmd], fun tr' hle _ _ =>
    ⟨?_, by simp [amf_rcv_fr_res_snd_ho_cmd]⟩⟩
  intro c hc
  simp only [amf_rcv_fr_res_snd_ho_cmd, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨amfKey_later hle hk, hka, hnh, kdEv5_later (Trace.erase.mono _ _ hle) hkd⟩
  · (try dsimp only [amf_rcv_fr_res_snd_ho_cmd.msgIn, amf_rcv_fr_res_snd_ho_cmd.msgOut]; rw [hnas])
    exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hgid, hncc, pub_publishable _ _⟩)))⟩

theorem gnbFwd_ok : RuleInvP gnb_fwd_ho_cm (fun _ _ => (noL.1, fun _ => noL.2)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_gNB σ.gNB_ID σ.K_gNB σ.AMF_ID σ.gNB_UE_ID σ.eNB_ID)))
    (by simp [gnb_fwd_ho_cm])
  have h3 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_N2 σ.AMF_ID σ.gNB_ID
    ⟪pub "ho_cmd", σ.gNB_UE_ID, σ.NCC, σ.NAS_COUNT⟫))) (by simp [gnb_fwd_ho_cm])
  obtain ⟨hh1, hmem1⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.St_2_gNB σ.gNB_ID σ.K_gNB
    σ.AMF_ID σ.gNB_UE_ID σ.eNB_ID))) (by simp [gnb_fwd_ho_cm])
  obtain ⟨hh3, hmem3⟩ := mem_zip_of_length hlen (Prem.linear (LFact.user (Fact.RcvS σ.cid_N2 σ.AMF_ID σ.gNB_ID
    ⟪pub "ho_cmd", σ.gNB_UE_ID, σ.NCC, σ.NAS_COUNT⟫))) (by simp [gnb_fwd_ho_cm])
  have hfw : gnbFwd tr.erase σ.K_gNB σ.eNB_ID σ.NCC σ.NAS_COUNT :=
    ⟨hh1, σ.gNB_ID, σ.AMF_ID, σ.gNB_UE_ID, hst _ hmem1, hh3, σ.cid_N2, hst _ hmem3⟩
  simp only [Prem.fact, stateInv_user] at h1 h3
  obtain ⟨⟨K, hkg, hk⟩, hgid, he⟩ := (h1 : (∃ K, _) ∧ _ ∧ _)
  obtain ⟨hncc, hnas⟩ := (h3 : chanInv _ _ _ tr).2.2.1.2.2.2 _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, gnb_fwd_ho_cm], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [gnb_fwd_ho_cm, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨K, hkg, Bytes.Invariant.mono_fast _ _ _ hle hk⟩, Bytes.Publishable.mono_fast _ _ _ hle hgid,
      Bytes.Publishable.mono_fast _ _ _ hle he⟩
  · intro o ho
    simp only [gnb_fwd_ho_cm, List.mem_singleton] at ho
    subst ho
    refine senc_pub (Bytes.Publishable.mono_fast _ _ _ hle (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, he, hncc, hnas⟩))) ?_ ?_
    · rw [hkg]; exact kdf_Inv (Bytes.Invariant.mono_fast _ _ _ hle hk) (pub_publishable _ _).1
    · refine ⟨fun K' _ e n a hm => ?_, fun hm => (pair_ne_pub hm).elim⟩
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, rfl, rfl⟩ := this
      exact gnbFwd_later (Trace.erase.mono _ _ hle) hfw⟩

theorem ueRcv_ok : RuleInvF ue_rcv_ho_cmd_snd_ho_complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.K_AMF σ.K_gNB σ.AMF_ID σ.gNB_ID σ.eNB_ID)))
    (by simp [ue_rcv_ho_cmd_snd_ho_complete])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_cmd", σ.eNB_ID, σ.NCC, σ.NAS_COUNT⟫,
    σ.K_gNB))) (by simp [ue_rcv_ho_cmd_snd_ho_complete])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨hk, hkg, he⟩ := (h1 : amfKey σ.K_AMF σ.AMF_ID σ.SUPI tr ∧ _ ∧ _)
  rw [esenc] at h3
  have hmi := (senc_inv h3).1
  have hnas : σ.NAS_COUNT.Invariant tr := tuple_args_Invariant sig_known rfl hmi σ.NAS_COUNT (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact kdInv_enbs
  · intro c hc
    simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_singleton] at hc
    subst hc
    exact ⟨amfKey_later hle hk, hkg, σ.eNB_ID, rfl⟩
  · intro o ho
    simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_singleton] at ho
    subst ho
    have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk.1.2.1
    have hka := kdf_Inv hk' (Bytes.Invariant.mono_fast _ _ _ hle hnas)
    refine senc_pub (tuple_pub (by simp) (by simp [pub_publishable])) ?_ ?_
    · exact kdf_Inv (nh0_Inv hka) (Bytes.Invariant.mono_fast _ _ _ hle he)
    · refine ⟨fun K' _ e n a hm => (pair_ne_pub hm.symm).elim, fun _ => ⟨σ.SUPI, σ.eNB_ID, tr.length, ?_⟩⟩
      exact actionAt_of_loggedAt hlog (by simp [ue_rcv_ho_cmd_snd_ho_complete])⟩

theorem enbCompl_ok : RuleInvF enb_rcv_ho_complete_snd_ho_notify (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.S1 σ.cid_S1 σ.eNB_ID σ.MME_ID)))
    (by simp [enb_rcv_ho_complete_snd_ho_notify])
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_eNB σ.eNB_ID σ.K_eNB_star σ.NH σ.MME_ID σ.MME_UE_S1AP_ID
    σ.eNB_UE_S1AP_ID))) (by simp [enb_rcv_ho_complete_snd_ho_notify])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h2 : σ.cid_S1.Publishable tr := h2
  have h1 : (∃ NH, σ.K_eNB_star = KDF NH σ.eNB_ID) ∧ isFresh σ.eNB_ID = true := h1
  refine ⟨by simp [eventInv_mkInstance, enb_rcv_ho_complete_snd_ho_notify, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [enb_rcv_ho_complete_snd_ho_notify]⟩⟩
  intro c hc
  simp only [enb_rcv_ho_complete_snd_ho_notify, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h1
  · exact chan_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) (by simpa [tuple] using pub_publishable "handover_notify" tr')⟩

theorem mmeNotify_ok : RuleInvF mme_rcv_ho_notify (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_MME σ.MME_ID σ.K_ASME σ.NH σ.NCC σ.AMF_ID σ.gNB_UE_ID
    σ.eNB_ID σ.MME_UE_S1AP_ID))) (by simp [mme_rcv_ho_notify])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : mmeRcv tr.erase σ.MME_ID σ.K_ASME σ.NH := (h1 : _ ∧ _ ∧ _).2.2
  refine ⟨by simp [eventInv_mkInstance, mme_rcv_ho_notify, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [mme_rcv_ho_notify]⟩⟩
  intro c hc
  simp only [mme_rcv_ho_notify, List.mem_singleton] at hc
  subst hc
  exact mmeRcv_later (Trace.erase.mono _ _ hle) h1⟩

theorem hoDone_ok : RuleInvF handover_done (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_AMF σ.AMF_ID σ.K_ASME σ.K_AMF σ.NH σ.SUPI)))
    (by simp [handover_done])
  have h2 := hprems (Prem.linear (LFact.user (Fact.St_3_MME σ.MME_ID σ.K_ASME σ.NH))) (by simp [handover_done])
  have h3 := hprems (Prem.linear (LFact.user (Fact.St_2_eNB σ.eNB_ID σ.K_eNB_star))) (by simp [handover_done])
  have h5 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.SUPI σ.K_AMF σ.K_gNB σ.K_ASME σ.K_eNB_star σ.AMF_ID)))
    (by simp [handover_done])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3 h5
  obtain ⟨⟨hk, g, hku⟩, hka, hnh, hkd⟩ := (h1 : amfKey σ.K_AMF σ.AMF_ID σ.SUPI tr ∧ _ ∧ _ ∧ _)
  have h2 : mmeRcv tr.erase σ.MME_ID σ.K_ASME σ.NH := h2
  obtain ⟨⟨NH', hks⟩, hef⟩ := (h3 : (∃ NH, σ.K_eNB_star = KDF NH σ.eNB_ID) ∧ isFresh σ.eNB_ID = true)
  obtain ⟨-, hkg, e, hks'⟩ := (h5 : amfKey σ.K_AMF σ.AMF_ID σ.SUPI tr ∧ σ.K_gNB = KDF σ.K_AMF MAX ∧
    ∃ e, σ.K_eNB_star = KDF (nh0 σ.K_ASME) e)
  have he : σ.eNB_ID = e := (kdf_inj (hks.symm.trans hks')).2
  rw [hnh, hka] at h2
  have tag : ∀ {a b : String} {x y : Bytes}, a ≠ b → ⟪pub a, x⟫ ≠ ⟪pub b, y⟫ :=
    fun hne h => pub_ne hne (pair_inj' h).1
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [handover_done], by simp [handover_done]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [handover_done, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  · refine ⟨fun K h => ?_, fun _ h => (tag (by decide) h).elim, fun _ h => (tag (by decide) h).elim,
      fun _ h => (tag (by decide) h).elim⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    exact ⟨σ.AMF_ID, hk, by simp [handover_done]⟩
  · refine ⟨fun _ h => (tag (by decide) h).elim, fun q h => ?_, fun _ h => (tag (by decide) h).elim,
      fun _ h => (tag (by decide) h).elim⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    exact ⟨σ.K_AMF, σ.AMF_ID, σ.SUPI, g, hka, hk, hku, by simp [handover_done]⟩
  · refine ⟨fun _ h => (tag (by decide) h).elim, fun _ h => (tag (by decide) h).elim, fun r h => ?_,
      fun _ h => (tag (by decide) h).elim⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    exact ⟨σ.K_AMF, σ.AMF_ID, σ.SUPI, g, hkg, hk, hku, by simp [handover_done], by simp [handover_done]⟩
  · refine ⟨fun _ h => (tag (by decide) h).elim, fun _ h => (tag (by decide) h).elim,
      fun _ h => (tag (by decide) h).elim, fun s h => ?_⟩
    obtain ⟨-, rfl⟩ := pair_inj' h
    refine ⟨σ.K_AMF, σ.AMF_ID, σ.SUPI, g, σ.eNB_ID, σ.MME_ID, by rw [hks', ← he, hka], hef, hk, hku, h2, hkd,
      ?_, ?_, ?_⟩ <;> simp [handover_done]⟩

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
  · exact ⟨_, revAmf_ok.toU.toP⟩
  · exact ⟨_, revAsme_ok.toU.toP⟩
  · exact ⟨_, revGnb_ok.toU.toP⟩
  · exact ⟨_, revEnb_ok.toU.toP⟩
  · exact ⟨_, revNh_ok.toU.toP⟩
  · exact ⟨_, gnbSnd_ok.toU.toP⟩
  · exact ⟨_, amfRcv_ok.toU.toP⟩
  · exact ⟨_, mmeRcv_ok⟩
  · exact ⟨_, enbRcv_ok.toU.toP⟩
  · exact ⟨_, mmeAck_ok.toU.toP⟩
  · exact ⟨_, amfRes_ok.toU.toP⟩
  · exact ⟨_, gnbFwd_ok⟩
  · exact ⟨_, ueRcv_ok.toU.toP⟩
  · exact ⟨_, enbCompl_ok.toU.toP⟩
  · exact ⟨_, mmeNotify_ok.toU.toP⟩
  · exact ⟨_, hoDone_ok.toU.toP⟩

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

/-- The label of a `K_AMF` on the trace. -/
theorem amf_trP {trP : ProofTrace} {j : Nat} {K A : Bytes} (h : amfOk K A (trP.prefix j)) :
    K.label trP = amfLabel A K := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2

/-- A known key derivation: revealed (or as the label says), or all its arguments' labels are corrupt. -/
theorem known_kdf {trP : ProofTrace} (hinv : trP.Invariant) {k : Nat} {a b : Bytes}
    (hk : ActionAt trP.erase k (LAction.K (KDF a b) : LAction Action)) :
    (kdfLabelH [a, b]).IsCorrupt trP.erase ∨ ((a.label trP).IsCorrupt trP.erase ∧ (b.label trP).IsCorrupt trP.erase) := by
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hk
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki)] at hkc
  have hkc' : ((node "KDF" [a, b]).label trP).IsCorrupt trP.erase := by rw [← ek]; exact hkc
  rcases kdf_corrupt (c := "KDF") kdf_role (by decide) hkc' with h | h
  · exact .inl h
  · exact .inr ⟨h a (by simp), h b (by simp)⟩


/-! ## Where a received `fr_req` comes from (D81)

A stored `RcvS(cid, A, B, m)` was sent with `SndS(cid, A, B, m)`, or injected: then the compromise
logged `Rev(B, 'secureChannel')`, and the attacker knew `<cid, A, B, m>`. A stored `fr_req` of
`K_ASME = KDF(K_AMF, nas)` was sent by the AMF step that consumed the `St_1_AMF` of `K_AMF`, which
`init_UE` stores once (a fresh `K_AMF`); in a linear trace one step consumes it, so the `fr_req`s of a
`K_ASME` have one receiver. -/

section Origin

variable {es : List (Entry Fact Action)}

theorem rcvs_origin (hes : ReachableE rules es) {i : Nat} {cid A B m : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    (∃ i' : Nat, es[i']? = some (.st (.user (Fact.SndS cid A B m)))) ∨
      ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev B (pub "secureChannel")))) ∧
        ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [receive_secure] using this
  match hs, hln with
  | [u], _ =>
    obtain ⟨-, hu⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    simp only [receive_secure, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.RcvS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hu
      have hm2 : _ ∈ _ := List.getElem_mem hc2
      rw [hf2] at hm2
      rcases mem_rules hstep2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm2; done)
      · have hln2 : hs2.length = 1 := by have := hstep2.checks.1; simpa [send_secure] using this
        match hs2, hln2 with
        | [u2], _ =>
          obtain ⟨-, hu2⟩ := hstep2.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
          simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu2
          simp only [send_secure, List.length_cons, List.length_nil] at hc2 hf2
          match c2, hc2 with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf2
            obtain ⟨h1, h2, h3, h4⟩ := hf2
            exact .inl ⟨u2, by rw [hu2, h1, h2, h3, h4]⟩
      · have hln2 : hs2.length = 1 := by have := hstep2.checks.1; simpa [secureChannel_compromised_in] using this
        match hs2, hln2 with
        | [u2], _ =>
          obtain ⟨-, hu2⟩ := hstep2.prem _ (List.getElem_mem (n := 0) (by simp [secureChannel_compromised_in]))
          simp only [secureChannel_compromised_in, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
            Prem.fact] at hu2
          simp only [secureChannel_compromised_in, List.length_cons, List.length_nil] at hc2 hf2
          match c2, hc2 with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf2
            obtain ⟨h1, h2, h3, h4⟩ := hf2
            obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2
            refine .inr ⟨⟨pre2.length + secureChannel_compromised_in.nFresh, ?_⟩, ⟨p0.length, ?_⟩⟩
            · rw [actionAt_build trace_disjoint]
              exact ⟨_, hstep2.event, by simp [Rule.instAt, mkInstance, secureChannel_compromised_in, h3]⟩
            · rw [actionAt_build trace_disjoint]
              refine ⟨isendInst ⟪σ2.cid, σ2.A, σ2.B, σ2.x⟫, ?_, ?_⟩
              · rw [getElem?_of_prefix hp0 (by simp)]
                simp
              · simp [isendInst, h1, h2, h3, h4]

/-- A stored `St_1_AMF` is a conclusion of `init_UE`, whose `K_AMF` is its second fresh value. -/
theorem st1amf_prod (hes : ReachableE rules es) {u : Nat} {A K nas S gid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_AMF A K nas S gid)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ K = freshValue (p.length + 1) 32 ∧ u = p.length + init_UE.nFresh + 1 + 4 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 4, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_AMF.injEq] at hf
    refine ⟨pre, σ, hs, hstep, ?_, rfl⟩
    rw [← hf.2.1]
    (try dsimp only [init_UE.K_AMF, init_UE.gNB_UE_ID, init_UE.K_gNB, init_UE.NAS_COUNT])
    exact freshVec_get _ _ 1 (by decide)
  | 0, _ | 1, _ | 2, _ | 3, _ => simp at hf

/-- A stored `fr_req` is the fifth conclusion of an AMF step, which consumed a `St_1_AMF`. -/
theorem frreq_prod (hes : ReachableE rules es) {i : Nat} {cid A B Ka id e NH ncc : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid A B ⟪pub "fr_req", Ka, id, e, NH, ncc⟫)))) :
    ∃ (ev : Nat) (ri : RuleInstance Action) (u : Nat) (K nas S gid : Bytes),
      es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
      es[u]? = some (.st (.user (Fact.St_1_AMF A K nas S gid))) ∧ Ka = KDF K nas ∧ i = ev + 5 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  all_goals first
    | (simp only [amf_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
       have hln : hs.length = 4 := by have := hstep.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
       match hs, hln with
       | [u, u1, u2, u3], _ =>
         obtain ⟨-, hu⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_ho_req_snd_fr_req]))
         simp only [amf_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
           Prem.fact] at hu
         match c, hc with
         | 4, _ =>
           simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
           obtain ⟨-, h2, -, h4⟩ := hf
           have := tuple_inj sig_known rfl (by simp) h4
           simp only [List.cons.injEq] at this
           refine ⟨pre.length + amf_rcv_ho_req_snd_fr_req.nFresh, _, u, σ.K_AMF, σ.NAS_COUNT, σ.SUPI, σ.gNB_UE_ID,
             hstep.event, by simp [Rule.instAt, mkInstance, amf_rcv_ho_req_snd_fr_req, Prem.isLinear], ?_,
             this.2.1.symm, by omega⟩
           rw [hu, h2]
         | 0, _ | 1, _ | 2, _ | 3, _ => simp at hf)
    | (simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
         gnb_snd_ho_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res,
         amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut,
         mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut,
         amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
       obtain ⟨-, -, -, h4⟩ := hm
       first
         | exact (tag_ne (by decide) h4).elim
         | exact (tag_ne (by decide) h4.symm).elim
         | exact (pair_ne_pub h4).elim
         | exact (pair_ne_pub h4.symm).elim)

/-- **The `fr_req`s of one `K_ASME` have one receiver.** -/
theorem frreq_unique (hes : ReachableE rules es) (hl : LinearE es) {i i' : Nat}
    {cid A B K id e NH ncc cid' A' B' id' e' NH' ncc' : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid A B ⟪pub "fr_req", KDF K (pub "0"), id, e, NH, ncc⟫))))
    (hi' : es[i']? = some (.st (.user (Fact.SndS cid' A' B' ⟪pub "fr_req", KDF K (pub "0"), id', e', NH', ncc'⟫)))) :
    B = B' := by
  obtain ⟨ev, ri, u, K1, nas, S, gid, he, hlu, hu, hK, rfl⟩ := frreq_prod hes hi
  obtain ⟨ev', ri', u', K1', nas', S', gid', he', hlu', hu', hK', rfl⟩ := frreq_prod hes hi'
  obtain ⟨rfl, -⟩ := kdf_inj hK
  obtain ⟨rfl, -⟩ := kdf_inj hK'
  obtain ⟨p, σ, hs, hst, hk, rfl⟩ := st1amf_prod hes hu
  obtain ⟨p', σ', hs', hst', hk', rfl⟩ := st1amf_prod hes hu'
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hk.symm.trans hk')
  rw [← hp] at hlu'
  obtain ⟨rfl, -⟩ := hl _ _ 0 0 _ _ _ he he' hlu hlu'
  rw [hi] at hi'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.SndS.injEq] at hi'
  exact hi'.2.2.1

theorem es_of_mmeRcv {M Ka NH : Bytes} (h : mmeRcv (build es) M Ka NH) :
    ∃ (i : Nat) (cid A id e ncc : Bytes),
      es[i]? = some (.st (.user (Fact.RcvS cid A M ⟪pub "fr_req", Ka, id, e, NH, ncc⟫))) := by
  obtain ⟨i, cid, A, id, e, ncc, hi⟩ := h
  rw [at?_build_st trace_disjoint] at hi
  refine ⟨i, cid, A, id, e, ncc, ?_⟩
  cases he : es[i]? with
  | none => simp [he] at hi
  | some en => cases en <;> simp_all [Entry.st?]

theorem es_of_fwdRcv {Ka NH : Bytes} (h : fwdRcv (build es) Ka NH) :
    ∃ (i : Nat) (cid A B id e ncc : Bytes),
      es[i]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "fr_req", Ka, id, e, NH, ncc⟫))) ∧ scRev (build es) B := by
  obtain ⟨i, cid, A, B, id, e, ncc, hi, hB⟩ := h
  rw [at?_build_st trace_disjoint] at hi
  refine ⟨i, cid, A, B, id, e, ncc, ?_, hB⟩
  cases he : es[i]? with
  | none => simp [he] at hi
  | some en => cases en <;> simp_all [Entry.st?]

end Origin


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

/-- A corrupt `K_ASME = KDF(K_AMF, '0')`: `K_AMF` was revealed to its AMF, or `K_ASME` was, or the AMF's
    channels were compromised (the case analysis of `secret_k_asme`). -/
theorem kasme_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {K A S g : Bytes} {j0 : Nat}
    (hk : amfOk K A (trP.prefix j0)) (hku : K.HasUsage (amfUsage A S g) (trP.prefix j0))
    (hc : ((KDF K (pub "0")).label trP).IsCorrupt trP.erase) :
    (amfLabel A K).IsCorrupt trP.erase ∨
      (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev A ⟪pub "K_ASME", KDF K (pub "0")⟫))) ∨
      scRev trP.erase A := by
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := amf_trP hk
  have side : ∀ {A' S' g' : Bytes} {j' : Nat}, K.Invariant (trP.prefix j') →
      K.HasUsage (amfUsage A' S' g') (trP.prefix j') → A' = A ∨ (amfLabel A K).IsCorrupt trP.erase := by
    intro A' S' g' j' hki' hku'
    rcases usage_or_corrupt hkw hku with hu | hc
    · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
      · exact .inl (amfUsage_inj (hu'.symm.trans hu)).1
      · rw [hlab] at hc; exact .inr hc
    · rw [hlab] at hc; exact .inr hc
  rcases corrupt_kdf hc with hkdf | hall
  · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨Ka, hcd, -⟩ | ⟨j', X, Y, hn, hkd', hsc⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨A', K', S', g', hmem', hx, -, hki', hku'⟩ := hrev.2.1 _ rfl
        obtain ⟨rfl, -⟩ := kdf_inj hx
        rcases side hki' hku' with rfl | hc
        · exact .inr (.inl ⟨k', rk, hrk, hmem'⟩)
        · exact .inl hc
      · obtain ⟨S', g', K', A', -, hx, -⟩ := hrev.2.2.1 _ rfl
        exact absurd (kdf_inj hx).2 (pub_ne (by decide))
      · obtain ⟨NH, e, hx, he, -⟩ := hrev.2.2.2.1 _ rfl
        obtain ⟨-, rfl⟩ := kdf_inj hx
        exact absurd he (by rw [pub_not_fresh]; decide)
      · obtain ⟨K', -, hx, -⟩ := hrev.2.2.2.2.1 _ rfl
        exact absurd (kdf_inj hx).1 (fresh_ne_kdf hk.1)
    · simp only [List.cons.injEq] at hcd
      exact absurd hcd.2.1.symm kdf_ne_pub
    · obtain ⟨r1, hr1, hm1, -⟩ := act_inv hinv hn
      obtain ⟨r2, hr2, hm2, hkdi⟩ := act_inv hinv hkd'
      obtain rfl := eventLoggedAt_unique hr1 hr2
      obtain ⟨K', A', S', g', hx, hki', hku', hX⟩ := hkdi.2.2.1 _ rfl
      obtain ⟨rfl, -⟩ := kdf_inj hx
      obtain rfl := hX X Y hm1
      rcases side hki' hku' with rfl | hc
      · exact .inr (.inr hsc)
      · exact .inl hc
  · have hc := hall.1
    rw [hlab] at hc
    exact .inl hc

/-- **`secret_k_amf`**: a known `K_AMF` was revealed to the handover's AMF. -/
theorem secret_k_amf_proof : secret_k_amf := by
  rintro tr h - - p i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨A, hk, hA⟩ := hsec.1 p rfl
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K p : LAction Action)
  · obtain ⟨k, hkk⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hkk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), amf_trP hk] at hkc
    obtain ⟨j, hj⟩ := hkc
    exact .inr ⟨A, j, hj, ri, hri, hA⟩
  · exact .inl hK

/-- **`secret_k_asme`**: a known `K_ASME = KDF(K_AMF, '0')` was revealed to the handover's AMF, or
    `K_AMF` was, or the AMF's channels were compromised. -/
theorem secret_k_asme_proof : secret_k_asme := by
  rintro tr h - - p q i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨K, A, S, g, rfl, hk, hku, hA⟩ := hsec.2.1 q rfl
  obtain ⟨rj, hrj, -, hkd⟩ := act_inv hinv hj
  obtain ⟨y, hy⟩ := hkd.1 _ rfl
  obtain ⟨rfl, -⟩ := kdf_inj hy
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := amf_trP hk
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K (KDF K (pub "0")) : LAction Action)
  · obtain ⟨k, hkk⟩ := hK
    -- the usage of `K_AMF` names the handover's AMF, or `K_AMF` is corrupt
    have side : ∀ {A' S' g' : Bytes} {j' : Nat}, K.Invariant (trP.prefix j') →
        K.HasUsage (amfUsage A' S' g') (trP.prefix j') → A' = A ∨ (amfLabel A K).IsCorrupt trP.erase := by
      intro A' S' g' j' hki' hku'
      rcases usage_or_corrupt hkw hku with hu | hc
      · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
        · exact .inl (amfUsage_inj (hu'.symm.trans hu)).1
        · rw [hlab] at hc; exact .inr hc
      · rw [hlab] at hc; exact .inr hc
    have key : (amfLabel A K).IsCorrupt trP.erase ∨
        (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev A ⟪pub "K_ASME", KDF K (pub "0")⟫))) ∨
        scRev trP.erase A := by
      rcases known_kdf hinv hkk with hkdf | hall
      · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨Ka, hcd, -⟩ | ⟨j', X, Y, hn, hkd', hsc⟩
        · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
          rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
          · exact absurd (hrev.1 _ rfl) not_fresh_kdf
          · obtain ⟨A', K', S', g', hmem', hx, -, hki', hku'⟩ := hrev.2.1 _ rfl
            obtain ⟨rfl, -⟩ := kdf_inj hx
            rcases side hki' hku' with rfl | hc
            · exact .inr (.inl ⟨k', rk, hrk, hmem'⟩)
            · exact .inl hc
          · obtain ⟨S', g', K', A', -, hx, -⟩ := hrev.2.2.1 _ rfl
            exact absurd (kdf_inj hx).2 (pub_ne (by decide))
          · obtain ⟨NH, e, hx, he, -⟩ := hrev.2.2.2.1 _ rfl
            obtain ⟨-, rfl⟩ := kdf_inj hx
            exact absurd he (by rw [pub_not_fresh]; decide)
          · obtain ⟨K', -, hx, -⟩ := hrev.2.2.2.2.1 _ rfl
            exact absurd (kdf_inj hx).1 (fresh_ne_kdf hk.1)
        · simp only [List.cons.injEq] at hcd
          exact absurd hcd.2.1.symm kdf_ne_pub
        · obtain ⟨r1, hr1, hm1, -⟩ := act_inv hinv hn
          obtain ⟨r2, hr2, hm2, hkdi⟩ := act_inv hinv hkd'
          obtain rfl := eventLoggedAt_unique hr1 hr2
          obtain ⟨K', A', S', g', hx, hki', hku', hX⟩ := hkdi.2.2.1 _ rfl
          obtain ⟨rfl, -⟩ := kdf_inj hx
          obtain rfl := hX X Y hm1
          rcases side hki' hku' with rfl | hc
          · exact .inr (.inr hsc)
          · exact .inl hc
      · have hc := hall.1
        rw [hlab] at hc
        exact .inl hc
    rcases key with ⟨j', hj'⟩ | ⟨k', hk'⟩ | ⟨j', hj'⟩
    · exact .inr (.inr (.inl ⟨A, j', hj', ri, hri, hA⟩))
    · exact .inr (.inl ⟨A, k', hk', ri, hri, hA⟩)
    · exact .inr (.inr (.inr ⟨A, j', hj', ri, hri, hA⟩))
  · exact .inl hK

/-- **`secret_k_gnb`**: a known `K_gNB = KDF(K_AMF, 'MAX_NAS_COUNT')` was revealed to the handover's UE
    (its SUPI, which the usage of `K_AMF` names), or `K_AMF` was. -/
theorem secret_k_gnb_proof : secret_k_gnb := by
  rintro tr h - - p r i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨K, A, S, g, rfl, hk, hku, hA, hS⟩ := hsec.2.2.1 r rfl
  obtain ⟨rj, hrj, -, hkd⟩ := act_inv hinv hj
  obtain ⟨y, hy⟩ := hkd.2.1 _ rfl
  obtain ⟨rfl, -⟩ := kdf_inj hy
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := amf_trP hk
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K (KDF K MAX) : LAction Action)
  · obtain ⟨k, hkk⟩ := hK
    have key : (amfLabel A K).IsCorrupt trP.erase ∨
        ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev S ⟪pub "K_gNB", KDF K MAX⟫)) := by
      rcases known_kdf hinv hkk with hkdf | hall
      · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨Ka, hcd, -⟩ | ⟨j', X, Y, -, hkd', -⟩
        · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
          rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
          · exact absurd (hrev.1 _ rfl) not_fresh_kdf
          · obtain ⟨A', K', S', g', -, hx, -⟩ := hrev.2.1 _ rfl
            exact absurd (kdf_inj hx).2 (pub_ne (by decide))
          · obtain ⟨S', g', K', A', hmem', hx, -, hki', hku'⟩ := hrev.2.2.1 _ rfl
            obtain ⟨rfl, -⟩ := kdf_inj hx
            rcases usage_or_corrupt hkw hku with hu | hc
            · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
              · obtain ⟨-, rfl, -⟩ := amfUsage_inj (hu'.symm.trans hu)
                exact .inr ⟨k', rk, hrk, hmem'⟩
              · rw [hlab] at hc; exact .inl hc
            · rw [hlab] at hc; exact .inl hc
          · obtain ⟨NH, e, hx, he, -⟩ := hrev.2.2.2.1 _ rfl
            obtain ⟨-, rfl⟩ := kdf_inj hx
            exact absurd he (by rw [pub_not_fresh]; decide)
          · obtain ⟨K', -, hx, -⟩ := hrev.2.2.2.2.1 _ rfl
            exact absurd (kdf_inj hx).1 (fresh_ne_kdf hk.1)
        · simp only [List.cons.injEq] at hcd
          exact absurd hcd.2.1.symm kdf_ne_pub
        · obtain ⟨r2, hr2, -, hkdi⟩ := act_inv hinv hkd'
          obtain ⟨K', A', S', g', hx, -⟩ := hkdi.2.2.1 _ rfl
          exact absurd (kdf_inj hx).2 (pub_ne (by decide))
      · have hc := hall.1
        rw [hlab] at hc
        exact .inl hc
    rcases key with ⟨j', hj'⟩ | ⟨k', hk'⟩
    · exact .inr (.inr ⟨A, j', hj', ri, hri, hA⟩)
    · exact .inr (.inl ⟨S, k', hk', ri, hri, hS⟩)
  · exact .inl hK

/-- **`secret_k_enb_star`**, with the stored premises (D81): a known `K_eNB* = KDF(NH, eNB)` was revealed
    to its eNB; or `NH` was revealed (to the AMF of its `K_AMF`), or forwarded by an MME whose channels
    were compromised: that MME received the `fr_req` of `K_ASME`, which only the handover's AMF step sent,
    to the handover's MME (`frreq_unique`), or the attacker injected it, knowing `K_ASME`; or `K_ASME` is
    corrupt (`kasme_corrupt`). -/
theorem secret_k_enb_star_proof : secret_k_enb_star := by
  rintro tr h hlin - s t i j ⟨hi, hj⟩
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨K, A, S, g, e, M, rfl, hef, hk, hku, hmr, hkd, hA, he, hM⟩ := hsec.2.2.2 s rfl
  have hle := prefix_erase_le trP i
  have hmr := mmeRcv_later hle hmr
  obtain ⟨l, hl1, hl2⟩ := kdEv5_later hle hkd
  obtain ⟨rj, hrj, -, hkdj⟩ := act_inv hinv hj
  obtain ⟨y, hy⟩ := hkdj.2.2.2 _ rfl
  obtain ⟨rfl, -⟩ := kdf_inj hy
  have Hon : ∀ X, LAction.user (Action.Honest X) ∈ ri.actions →
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := fun X hX => ⟨ri, hri, hX⟩
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := amf_trP hk
  have side : ∀ {A' S' g' : Bytes} {j' : Nat}, K.Invariant (trP.prefix j') →
      K.HasUsage (amfUsage A' S' g') (trP.prefix j') → A' = A ∨ (amfLabel A K).IsCorrupt trP.erase := by
    intro A' S' g' j' hki' hku'
    rcases usage_or_corrupt hkw hku with hu | hc
    · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
      · exact .inl (amfUsage_inj (hu'.symm.trans hu)).1
      · rw [hlab] at hc; exact .inr hc
    · rw [hlab] at hc; exact .inr hc
  have fromAsme : (amfLabel A K).IsCorrupt trP.erase ∨
      (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev A ⟪pub "K_ASME", KDF K (pub "0")⟫))) ∨
      scRev trP.erase A →
      (¬∃ k, ActionAt trP.erase k (LAction.K (KDF (nh0 (KDF K (pub "0"))) e) : LAction Action)) ∨
      (∃ X k, ActionAt trP.erase k (LAction.user (Action.Rev X ⟪pub "K_eNB_star", KDF (nh0 (KDF K (pub "0"))) e⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      (∃ X k, ActionAt trP.erase k (LAction.user (Action.Rev X ⟪pub "NH", nh0 (KDF K (pub "0"))⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      (∃ X q k l, ActionAt trP.erase l (LAction.user (Action.KeyDerived ⟪pub "NH", nh0 (KDF K (pub "0"))⟫ q)) ∧
        ActionAt trP.erase k (LAction.user (Action.Rev X ⟪pub "K_ASME", q⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      (∃ X p q k l m, ActionAt trP.erase l (LAction.user (Action.KeyDerived ⟪pub "NH", nh0 (KDF K (pub "0"))⟫ q)) ∧
        ActionAt trP.erase m (LAction.user (Action.KeyDerived ⟪pub "K_ASME", q⟫ p)) ∧
        ActionAt trP.erase k (LAction.user (Action.Rev X ⟪pub "K_AMF", p⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      (∃ X k, ActionAt trP.erase k (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) := by
    rintro (⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨A, K, KDF K (pub "0"), k', l, l, hl2, hl1, hk', Hon A hA⟩))))
    · exact .inr (.inr (.inr (.inl ⟨A, KDF K (pub "0"), k', l, hl2, hk', Hon A hA⟩)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨A, k', hk', Hon A hA⟩))))
  refine (Classical.em (∃ k, ActionAt trP.erase k
    (LAction.K (KDF (nh0 (KDF K (pub "0"))) e) : LAction Action))).elim (fun ⟨k, hkk⟩ => ?_) (fun hK => .inl hK)
  rw [hes_eq] at hmr
  obtain ⟨iM, cidM, AM, idM, eM, nccM, hiM⟩ := es_of_mmeRcv hmr
  rcases known_kdf hinv hkk with hkdf | hall
  · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨Ka', hcd, -⟩ | ⟨j', X, Y, hn, hkd', -⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨A', K', S', g', -, hx, -⟩ := hrev.2.1 _ rfl
        rw [(kdf_inj hx).2] at hef; exact absurd hef (by rw [pub_not_fresh]; decide)
      · obtain ⟨S', g', K', A', -, hx, -⟩ := hrev.2.2.1 _ rfl
        rw [(kdf_inj hx).2] at hef; exact absurd hef max_not_fresh
      · obtain ⟨NH', e', hx, -, hmem⟩ := hrev.2.2.2.1 _ rfl
        obtain ⟨-, rfl⟩ := kdf_inj hx
        exact .inr (.inl ⟨e, k', ⟨rk, hrk, hmem⟩, Hon e he⟩)
      · obtain ⟨K', -, hx, -⟩ := hrev.2.2.2.2.1 _ rfl
        rw [(kdf_inj hx).2] at hef; exact absurd hef not_fresh_kdf
    · simp only [List.cons.injEq] at hcd
      rw [hcd.2.1] at hef; exact absurd hef not_fresh_kdf
    · obtain ⟨r2, hr2, hm2, hkdi⟩ := act_inv hinv hkd'
      obtain ⟨K', A', S', g', hx, -⟩ := hkdi.2.2.1 _ rfl
      rw [(kdf_inj hx).2] at hef; exact absurd hef (by rw [pub_not_fresh]; decide)
  · rcases corrupt_kdf hall.1 with hkdf | hall2
    · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨Ka', hcd, hfw⟩ | ⟨j', X, Y, hn, hkd', -⟩
      · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
        rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
        · exact absurd (hrev.1 _ rfl) not_fresh_kdf
        · obtain ⟨A', K', S', g', -, hx, -⟩ := hrev.2.1 _ rfl
          first | exact absurd (kdf_inj hx).2 kdf_ne_pub | exact absurd (kdf_inj hx).2.symm kdf_ne_pub
        · obtain ⟨S', g', K', A', -, hx, -⟩ := hrev.2.2.1 _ rfl
          first | exact absurd (kdf_inj hx).2 kdf_ne_pub | exact absurd (kdf_inj hx).2.symm kdf_ne_pub
        · obtain ⟨NH', e', hx, he', -⟩ := hrev.2.2.2.1 _ rfl
          rw [← (kdf_inj hx).2] at he'; exact absurd he' not_fresh_kdf
        · obtain ⟨K', hf', hx, A', S', g', hmem, hki', hku'⟩ := hrev.2.2.2.2.1 _ rfl
          obtain ⟨h1, -⟩ := kdf_inj hx
          obtain ⟨rfl, -⟩ := kdf_inj h1
          rcases side hki' hku' with hAA | hc
          · rw [hAA] at hmem
            exact .inr (.inr (.inl ⟨A, k', ⟨rk, hrk, hmem⟩, Hon A hA⟩))
          · exact fromAsme (.inl hc)
      · simp only [List.cons.injEq] at hcd
        obtain ⟨rfl, -⟩ := hcd
        rw [hes_eq] at hfw
        obtain ⟨iB, cid, A', B, id, e', ncc, hiB, hB⟩ := es_of_fwdRcv hfw
        rw [← hes_eq] at hB
        rcases rcvs_origin hes hiM with ⟨iM', hiM'⟩ | ⟨⟨k0, hk0⟩, -⟩
        · rcases rcvs_origin hes hiB with ⟨iB', hiB'⟩ | ⟨-, k1, hk1⟩
          · obtain rfl := frreq_unique hes hl hiB' hiM'
            obtain ⟨k0, hk0⟩ := hB
            exact .inr (.inr (.inr (.inr (.inr ⟨B, k0, hk0, Hon B hM⟩))))
          · rw [← hes_eq] at hk1
            obtain ⟨hki, hkc⟩ := known_corrupt hinv hk1
            have hm := tuple_corrupt sig_known rfl hkc
              ⟪pub "fr_req", KDF K (pub "0"), id, e', nh0 (KDF K (pub "0")), ncc⟫ (by simp)
            have hmi := tuple_args_Invariant sig_known rfl hki
              ⟪pub "fr_req", KDF K (pub "0"), id, e', nh0 (KDF K (pub "0")), ncc⟫ (by simp)
            have hka := tuple_corrupt sig_known rfl hm (KDF K (pub "0")) (by simp)
            have hkai := tuple_args_Invariant sig_known rfl hmi (KDF K (pub "0")) (by simp)
            rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkai)] at hka
            exact fromAsme (kasme_corrupt hinv hk hku hka)
        · rw [← hes_eq] at hk0
          exact .inr (.inr (.inr (.inr (.inr ⟨M, k0, hk0, Hon M hM⟩))))
      · obtain ⟨r2, hr2, hm2, hkdi⟩ := act_inv hinv hkd'
        obtain ⟨K', A', S', g', hx, -⟩ := hkdi.2.2.1 _ rfl
        first | exact absurd (kdf_inj hx).2 kdf_ne_pub | exact absurd (kdf_inj hx).2.symm kdf_ne_pub
    · exact fromAsme (kasme_corrupt hinv hk hku hall2.1)

end «5gs_to_eps_over_n26_handover»
