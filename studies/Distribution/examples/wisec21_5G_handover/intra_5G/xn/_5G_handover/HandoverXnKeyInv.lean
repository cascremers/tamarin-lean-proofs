/-
  Shared Bob DyLean invariant (TraceInvP / RuleInvP) and helper lemmas for the remaining five
  security lemmas of `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy`:
  `secret_k_amf`, `secret_k_gnb`, `secret_k_gnb_star`,
  `injectiveagreement_ue_tran_k_gnb`, and `injectiveagreement_tran_ue_k_gnb`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXn
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvP
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

namespace KeyInv

#tamarin_proof_traces roles [("KDF", Tamarin.Role.kdf)]

#tamarin_disjointness

/-! ## Labels and predicates -/

abbrev KDF (a b : Bytes) : Bytes := KDF(a, b)
abbrev MAX : Bytes := pub "MAX_NAS_COUNT"

/-- `X`'s secure channels were compromised. -/
def scRev (tr : ExecTrace) (X : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Rev X (pub "secureChannel")))

theorem scRev_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {X : Bytes} (h : scRev tr1 X) :
    scRev tr2 X :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- `R` was initialized as a Radio Access Network (`init_RAN`). -/
def ranAct (tr : ExecTrace) (R : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.RadioAccessNetwork R))

theorem ranAct_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {R : Bytes} (h : ranAct tr1 R) :
    ranAct tr2 R :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- The label of a SUPI: corrupt once revealed to the UE itself. -/
def supiLabel (S : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The label of a `K_SEAF`: corrupt once revealed to its UE. -/
def seafLabel (S K : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The label of a key derivation `KDF(args)`:
    1. explicitly revealed via `Rev(X, <t, KDF(args)>)`;
    2. a `K_gNB* = KDF(t, T)` for a fresh RAN `T` whose secure channels were compromised;
    3. a depth-2 next-hop key `NH_2 = KDF(a, KDF(b, KDF(c, d)))` (sent on N2 in `cn_snd_n2_path_switch_req_ack`,
       never used to derive any `K_gNB*`). -/
def kdfLabelXn (args : List Bytes) : Label where
  IsCorrupt tr :=
    (∃ j X t, ActionAt tr j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) ∨
    (∃ a T, args = [a, T] ∧ isFresh T = true ∧ ranAct tr T ∧ scRev tr T) ∨
    (∃ a b c d, args = [a, KDF b (KDF c d)])
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (fun ⟨j, X, t, hj⟩ => ⟨j, X, t, actionAt_later hle hj⟩)
      (fun h => h.imp
        (fun ⟨a, T, heq, hf, hr, hs⟩ => ⟨a, T, heq, hf, ranAct_later hle hr, scRev_later hle hs⟩)
        id)

/-- A stored `St_3_SRAN` witnessing that an S-RAN sent `ho_init` under `Kg`. -/
def sranSentHoInit (tr : ExecTrace) (Kg T ncc crnti : Bytes) : Prop :=
  ∃ i S Ks cid, (tr.at? i : Option (StE Fact)) =
    some ⟨LFact.user (Fact.St_3_SRAN S Kg Ks T crnti ncc cid)⟩

theorem sranSentHoInit_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {Kg T ncc crnti : Bytes}
    (h : sranSentHoInit tr1 Kg T ncc crnti) : sranSentHoInit tr2 Kg T ncc crnti := by
  obtain ⟨i, S, Ks, cid, hi⟩ := h
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, S, Ks, cid, this⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  encPredK k _ m tr :=
    (∀ T ncc crnti, m = ⟪pub "ho_init", T, ncc, crnti⟫ → sranSentHoInit tr.erase k T ncc crnti) ∧
    (m = pub "RRCReconfigurationComplete" →
      ∃ S T j, ActionAt tr.erase j
        (LAction.user (Action.Running S T ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", k⟫⟫))) ∧
    (∀ g, m = ⟪pub "MRU", g⟫ → ∃ j, ActionAt tr.erase j (LAction.user (Action.GUTI_SND g)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := kdfLabelXn args

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    refine ⟨fun T ncc crnti hm => sranSentHoInit_later (Trace.erase.mono _ _ hle) (h.1 T ncc crnti hm),
      fun hm => ?_,
      fun g hm => ?_⟩
    · obtain ⟨S, T, j, hj⟩ := h.2.1 hm
      exact ⟨S, T, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
    · obtain ⟨j, hj⟩ := h.2.2 g hm
      exact ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def supiOk (S : Bytes) (tr : ProofTrace) : Prop :=
  isFresh S = true ∧ S.Invariant tr ∧ S.label tr = supiLabel S

def seafOk (S K : Bytes) (tr : ProofTrace) : Prop :=
  isFresh K = true ∧ K.Invariant tr ∧ K.label tr = seafLabel S K

theorem supiOk_later {S : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : supiOk S tr1) :
    supiOk S tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono S tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

theorem seafOk_later {S K : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : seafOk S K tr1) :
    seafOk S K tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono K tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

/-- Parts of channel messages that receivers forward or store. -/
def pubParts (m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ T Ks ncc c p, m = ⟪pub "ho_req", T, Ks, ncc, c, p⟫ →
    Ks.Invariant tr ∧ c.Publishable tr ∧ p.Publishable tr) ∧
  (∀ ncc c c', m = ⟪pub "ho_req_ack", ncc, c, c'⟫ → c'.Publishable tr)

/-- A message in a secure channel to `B`: publishable once `B`'s channels are compromised. -/
def chanInv (cid B m : Bytes) (tr : ProofTrace) : Prop :=
  cid.Publishable tr ∧ m.Invariant tr ∧ pubParts m tr ∧
    ∀ tr', tr ≤ tr' → scRev tr'.erase B → m.Publishable tr'

/-- A UE's base key invariants during a handover. -/
def ueBase (S guti K0 K Kamf : Bytes) (tr : ProofTrace) : Prop :=
  supiOk S tr ∧ seafOk S K tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧ Kamf = KDF K S

theorem ueBase_later {S guti K0 K Kamf : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : ueBase S guti K0 K Kamf tr1) : ueBase S guti K0 K Kamf tr2 :=
  ⟨supiOk_later hle h.1, seafOk_later hle h.2.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.2.1,
    Bytes.Publishable.mono_fast _ _ _ hle h.2.2.2.1, h.2.2.2.2⟩

/-- A UE's derived `K_gNB*` invariant (after `ue_rcv_ran_init_{hkd,vkd}`). -/
def ueStar (S guti K0 K Kamf Ks T : Bytes) (tr : ProofTrace) : Prop :=
  ueBase S guti K0 K Kamf tr ∧ isFresh T = true ∧ T.Invariant tr ∧
    (Ks = KDF (KDF Kamf MAX) T ∨ Ks = KDF (KDF Kamf (KDF Kamf MAX)) T)

theorem ueStar_later {S guti K0 K Kamf Ks T : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : ueStar S guti K0 K Kamf Ks T tr1) : ueStar S guti K0 K Kamf Ks T tr2 :=
  ⟨ueBase_later hle h.1, h.2.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.2.1, h.2.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS cid _ B m => chanInv cid B m tr
    | .Sec cid _ B m => chanInv cid B m tr
    | .RcvS cid _ B m => chanInv cid B m tr
    | .CN x => x.Publishable tr
    | .NG_RAN x => x.Publishable tr ∧ isFresh x = true ∧ ranAct tr.erase x
    | .UE S c => supiOk S tr ∧ c.Publishable tr
    | .Ltk_sym S _ d => supiOk S tr ∧ ∃ K, d = ⟪pub "K_SEAF", K⟫ ∧ seafOk S K tr
    | .Session_key S _ d =>
        (∃ K, d = ⟪pub "K_AMF", KDF K S⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K, d = ⟪pub "K_gNB", KDF (KDF K S) MAX⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K T, d = ⟪pub "K_gNB", KDF (KDF (KDF K S) MAX) T⟫ ∧ supiOk S tr ∧ seafOk S K tr ∧
          isFresh T = true ∧ T.Invariant tr) ∨
        (∃ K T, d = ⟪pub "K_gNB", KDF (KDF (KDF K S) (KDF (KDF K S) MAX)) T⟫ ∧ supiOk S tr ∧ seafOk S K tr ∧
          isFresh T = true ∧ T.Invariant tr)
    | .Intermediate_key S _ _ d =>
        (∃ K, d = ⟪pub "NH", KDF (KDF K S) (KDF (KDF K S) MAX)⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ a b c e, d = ⟪pub "NH", KDF a (KDF b (KDF c e))⟫ ∧ a.Invariant tr ∧ b.Invariant tr ∧
          c.Invariant tr ∧ e.Invariant tr)
    | .PDU_Session p c S _ => p.Publishable tr ∧ c.Publishable tr ∧ S.Invariant tr
    | .St_1_SRAN _ Kg C NH _ p => Kg.Invariant tr ∧ C.Publishable tr ∧ NH.Invariant tr ∧ p.Publishable tr
    | .St_2_SRAN _ Kg _ T C ncc cid => Kg.Invariant tr ∧ T.Publishable tr ∧ C.Publishable tr ∧
        ncc.Publishable tr ∧ cid.Publishable tr
    | .St_3_SRAN _ Kg _ T C ncc cid => Kg.Invariant tr ∧ T.Publishable tr ∧ C.Publishable tr ∧
        ncc.Publishable tr ∧ cid.Publishable tr
    | .St_4_SRAN _ _ _ _ cid => cid.Publishable tr
    | .St_5_SRAN _ _ _ _ cid => cid.Publishable tr
    | .St_1_TRAN _ _ Ks C p _ cid => Ks.Invariant tr ∧ C.Publishable tr ∧ p.Publishable tr ∧ cid.Publishable tr
    | .St_2_TRAN _ _ Ks C p _ cid => Ks.Invariant tr ∧ C.Publishable tr ∧ p.Publishable tr ∧ cid.Publishable tr
    | .St_3_TRAN _ _ Ks C _ cid => Ks.Invariant tr ∧ C.Publishable tr ∧ cid.Publishable tr
    | .St_4_TRAN _ _ Ks C _ _ cid => Ks.Invariant tr ∧ C.Publishable tr ∧ cid.Publishable tr
    | .St_5_TRAN _ _ _ C => C.Publishable tr
    | .Xn a b => a.Publishable tr ∧ isFresh a = true ∧ ranAct tr.erase a ∧
        b.Publishable tr ∧ isFresh b = true ∧ ranAct tr.erase b
    | .St_1_UE S guti K0 K Kamf Kg NH _ _ =>
        ueBase S guti K0 K Kamf tr ∧ Kg = KDF Kamf MAX ∧ NH = Kg
    | .St_2_UE S guti K0 K Kamf Ks _ _ _ T =>
        ueStar S guti K0 K Kamf Ks T tr ∧
        ∃ j, ActionAt tr.erase j (LAction.user (Action.Running S T ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", Ks⟫⟫))
    | .St_3_UE S guti K0 K Kamf Ks _ _ _ T => ueStar S guti K0 K Kamf Ks T tr
    | .St_4_UE S guti K0 K Kamf Ks _ _ _ T => ueStar S guti K0 K Kamf Ks T tr
    | .St_5_UE S guti K0 _ c => supiOk S tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧ c.Publishable tr
    | .St_1_CN _ _ Kamf p NH _ _ =>
        Kamf.Invariant tr ∧ p.Publishable tr ∧
        (∃ a b c, NH = KDF a (KDF b c) ∧ a.Invariant tr ∧ b.Invariant tr ∧ c.Invariant tr)
    | .St_2_CN _ _ Kamf p NH _ _ =>
        Kamf.Invariant tr ∧ p.Publishable tr ∧
        (∃ a b c, NH = KDF a (KDF b c) ∧ a.Invariant tr ∧ b.Invariant tr ∧ c.Invariant tr)
    | .St_3_CN _ _ Kamf p _ _ _ => Kamf.Invariant tr ∧ p.Publishable tr
    | .St_4_CN _ p _ => p.Publishable tr
    | .N2 cid _ _ => cid.Publishable tr
    | .N3 cid _ _ => cid.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have hp : ∀ {x : Bytes}, x.Publishable tr1 → x.Publishable tr2 := fun h => Bytes.Publishable.mono_fast _ _ _ hle h
    have hi : ∀ {x : Bytes}, x.Invariant tr1 → x.Invariant tr2 := fun h => Bytes.Invariant.mono_fast _ _ _ hle h
    have hch : ∀ {cid B m : Bytes}, chanInv cid B m tr1 → chanInv cid B m tr2 := by
      intro cid B m ⟨hc, hm, ⟨p1, p2⟩, hr⟩
      refine ⟨hp hc, hi hm, ⟨fun T Ks ncc c p he => ?_, fun ncc c c' he => hp (p2 ncc c c' he)⟩,
        fun tr' h2 hs => hr tr' (Trace.le_trans _ _ _ hle h2) hs⟩
      obtain ⟨h1, h2, h3⟩ := p1 T Ks ncc c p he
      exact ⟨hi h1, hp h2, hp h3⟩
    cases f with
    | SndS cid A B m => exact hch h
    | Sec cid A B m => exact hch h
    | RcvS cid A B m => exact hch h
    | CN x => exact hp h
    | NG_RAN x => exact ⟨hp h.1, h.2.1, ranAct_later (Trace.erase.mono _ _ hle) h.2.2⟩
    | UE S c => exact ⟨supiOk_later hle h.1, hp h.2⟩
    | Ltk_sym S c d => obtain ⟨hs, K, hd, hk⟩ := h; exact ⟨supiOk_later hle hs, K, hd, seafOk_later hle hk⟩
    | Session_key S X d =>
      rcases h with ⟨K, hd, hs, hk⟩ | ⟨K, hd, hs, hk⟩ | ⟨K, T, hd, hs, hk, hf, ht⟩ | ⟨K, T, hd, hs, hk, hf, ht⟩
      · exact .inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩
      · exact .inr (.inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩)
      · exact .inr (.inr (.inl ⟨K, T, hd, supiOk_later hle hs, seafOk_later hle hk, hf, hi ht⟩))
      · exact .inr (.inr (.inr ⟨K, T, hd, supiOk_later hle hs, seafOk_later hle hk, hf, hi ht⟩))
    | Intermediate_key S R c d =>
      rcases h with ⟨K, hd, hs, hk⟩ | ⟨a, b, e, g, hd, ha, hb, he, hg⟩
      · exact .inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩
      · exact .inr ⟨a, b, e, g, hd, hi ha, hi hb, hi he, hi hg⟩
    | PDU_Session p c S R => exact ⟨hp h.1, hp h.2.1, hi h.2.2⟩
    | St_1_SRAN R Kg C NH ncc p => exact ⟨hi h.1, hp h.2.1, hi h.2.2.1, hp h.2.2.2⟩
    | St_2_SRAN R Kg Ks T C ncc cid => exact ⟨hi h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2.1, hp h.2.2.2.2⟩
    | St_3_SRAN R Kg Ks T C ncc cid => exact ⟨hi h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2.1, hp h.2.2.2.2⟩
    | St_4_SRAN R Kg Ks T cid => exact hp h
    | St_5_SRAN R Kg Ks T cid => exact hp h
    | St_1_TRAN T R Ks C p ncc cid => exact ⟨hi h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_2_TRAN T R Ks C p ncc cid => exact ⟨hi h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_3_TRAN T R Ks C ncc cid => exact ⟨hi h.1, hp h.2.1, hp h.2.2⟩
    | St_4_TRAN T R Ks C NH ncc cid => exact ⟨hi h.1, hp h.2.1, hp h.2.2⟩
    | St_5_TRAN T R Ks C => exact hp h
    | Xn a b =>
      exact ⟨hp h.1, h.2.1, ranAct_later (Trace.erase.mono _ _ hle) h.2.2.1,
        hp h.2.2.2.1, h.2.2.2.2.1, ranAct_later (Trace.erase.mono _ _ hle) h.2.2.2.2.2⟩
    | St_1_UE S guti K0 K Kamf Kg NH ncc R => exact ⟨ueBase_later hle h.1, h.2⟩
    | St_2_UE S guti K0 K Kamf Ks NH ncc R T =>
      obtain ⟨hs, j, hj⟩ := h
      exact ⟨ueStar_later hle hs, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
    | St_3_UE S guti K0 K Kamf Ks NH ncc R T => exact ueStar_later hle h
    | St_4_UE S guti K0 K Kamf Ks NH ncc R T => exact ueStar_later hle h
    | St_5_UE S guti K0 T c => exact ⟨supiOk_later hle h.1, hi h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_1_CN c K Kamf p NH ncc R =>
      obtain ⟨ha, hpd, x, y, z, hnh, hx, hy, hz⟩ := h
      exact ⟨hi ha, hp hpd, x, y, z, hnh, hi hx, hi hy, hi hz⟩
    | St_2_CN c K Kamf p NH ncc R =>
      obtain ⟨ha, hpd, x, y, z, hnh, hx, hy, hz⟩ := h
      exact ⟨hi ha, hp hpd, x, y, z, hnh, hi hx, hi hy, hi hz⟩
    | St_3_CN c K Kamf p NH ncc T => exact ⟨hi h.1, hp h.2⟩
    | St_4_CN c p T => exact hp h
    | N2 cid R c => exact hp h
    | N3 cid R c => exact hp h

/-- What a `Rev(X, d)` reveals. -/
def revInv (d : Bytes) (acts : List (LAction Action)) : Prop :=
  (∀ x, d = ⟪pub "SUPI", x⟫ → isFresh x = true) ∧
  (∀ x, d = ⟪pub "K_SEAF", x⟫ → isFresh x = true) ∧
  (∀ x, d = ⟪pub "K_AMF", x⟫ → ∃ S K, x = KDF K S ∧ isFresh K = true ∧ isFresh S = true ∧
    LAction.user (Action.Rev S ⟪pub "K_AMF", x⟫) ∈ acts) ∧
  (∀ x, d = ⟪pub "K_gNB", x⟫ → ∃ S K, isFresh K = true ∧ isFresh S = true ∧
    (x = KDF (KDF K S) MAX ∨
     (∃ T, isFresh T = true ∧ x = KDF (KDF (KDF K S) MAX) T) ∨
     (∃ T, isFresh T = true ∧ x = KDF (KDF (KDF K S) (KDF (KDF K S) MAX)) T)) ∧
    LAction.user (Action.Rev S ⟪pub "K_gNB", x⟫) ∈ acts) ∧
  (∀ x, d = ⟪pub "NH", x⟫ →
    (∃ S K, isFresh K = true ∧ isFresh S = true ∧
      x = KDF (KDF K S) (KDF (KDF K S) MAX) ∧
      LAction.user (Action.Rev S ⟪pub "NH", x⟫) ∈ acts) ∨
    (∃ a b c e, x = KDF a (KDF b (KDF c e)))) ∧
  (∀ t x, d = ⟪t, x⟫ → t = pub "SUPI" ∨ t = pub "K_SEAF" ∨ t = pub "K_AMF" ∨ t = pub "K_gNB" ∨ t = pub "NH")

/-- What `KeyDerived(d, p, q, s)` and `Bind(d, t)` record. -/
def kdInv (d p q s : Bytes) (acts : List (LAction Action)) : Prop :=
  (∀ x, d = ⟪pub "K_AMF", x⟫ → x = q ∧ q = KDF p s) ∧
  (∀ x, d = ⟪pub "K_gNB", x⟫ → q = KDF p s ∧ x = KDF q MAX) ∧
  (∀ x, d = ⟪pub "K_gNB_star", x⟫ → q = KDF p s ∧
    ∀ t, LAction.user (Action.Bind ⟪pub "K_gNB_star", x⟫ t) ∈ acts →
      ∃ T, x = KDF t T ∧ (t = KDF q MAX ∨ t = KDF q (KDF q MAX)))

/-- What `Secret(d)` records with its honest parties. -/
def secInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ q, d = ⟪pub "K_AMF", q⟫ → ∃ S K, q = KDF K S ∧ supiOk S tr ∧ seafOk S K tr ∧
    LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ r, d = ⟪pub "K_gNB", r⟫ → ∃ S K, r = KDF (KDF K S) MAX ∧ supiOk S tr ∧ seafOk S K tr ∧
    LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ r, d = ⟪pub "K_gNB_star", r⟫ → ∃ S K T, supiOk S tr ∧ seafOk S K tr ∧
    isFresh T = true ∧ T.Invariant tr ∧
    (r = KDF (KDF (KDF K S) MAX) T ∨ r = KDF (KDF (KDF K S) (KDF (KDF K S) MAX)) T) ∧
    LAction.user (Action.Honest S) ∈ acts ∧ LAction.user (Action.Honest T) ∈ acts)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev _ d => revInv d acts
    | .KeyDerived d p q s => kdInv d p q s acts
    | .Secret d => secInv d acts tr
    | .RadioAccessNetwork R => R.Publishable tr ∧ R.label tr = Label.pub
    | .GUTI_SND g => g.Publishable tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Term and label helpers -/

theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl

theorem kdf_Inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (KDF a b).Invariant tr := by
  show KDF(a, b).Invariant tr
  rw [ek]; exact (node_Invariant_kdf kdf_role (by decide) _ _).2 (by simp [ha, hb])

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

theorem tag_ne {a b : String} {x y : Bytes} {r r' : List Bytes} (hne : a ≠ b)
    (h : tuple sig (pub a :: x :: r) = tuple sig (pub b :: y :: r')) : False :=
  pub_ne hne (tuple_head h)

theorem union_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    union(a, b).Publishable tr :=
  app_publishable sig_known _ _ (by simp [ha, hb])

theorem fresh_pub {x : Bytes} {tr : ProofTrace}
    (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage Usage.nothing tr) :
    x.Publishable tr := ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem lpub {x : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (h : x.Publishable tr) :
    x.Publishable tr' := Bytes.Publishable.mono_fast _ _ _ hle h

theorem linv {x : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (h : x.Invariant tr) :
    x.Invariant tr' := Bytes.Invariant.mono_fast _ _ _ hle h

theorem kdf_rev_pub {args : List Bytes} {tr : ProofTrace} (hi : (app sig "KDF" args).Invariant tr)
    (h : ∃ j X t, ActionAt tr.erase j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) :
    (app sig "KDF" args).Publishable tr := by
  refine ⟨hi, ?_⟩
  rw [ek args, node_label_kdf kdf_role (by decide)]
  intro T hT _
  obtain ⟨j, X, t, hj⟩ := h
  simp only [Label.isCorrupt_join]
  exact .inl (.inl ⟨j, X, t, actionAt_later hT hj⟩)

theorem nh2_pub {a b c d : Bytes} {tr : ProofTrace}
    (ha : a.Invariant tr) (hb : b.Invariant tr) (hc : c.Invariant tr) (hd : d.Invariant tr) :
    (KDF a (KDF b (KDF c d))).Publishable tr := by
  refine ⟨kdf_Inv ha (kdf_Inv hb (kdf_Inv hc hd)), ?_⟩
  rw [show KDF a (KDF b (KDF c d)) = app sig "KDF" [a, KDF b (KDF c d)] from rfl,
    ek, node_label_kdf kdf_role (by decide)]
  intro T _ _
  simp only [Label.isCorrupt_join]
  exact .inl (.inr (.inr ⟨a, b, c, d, rfl⟩))

theorem kdf_ran_sc_pub {a T : Bytes} {tr : ProofTrace}
    (ha : a.Invariant tr) (ht : T.Invariant tr) (hf : isFresh T = true)
    (hran : ranAct tr.erase T) (hsc : scRev tr.erase T) :
    (KDF a T).Publishable tr := by
  refine ⟨kdf_Inv ha ht, ?_⟩
  rw [show KDF a T = app sig "KDF" [a, T] from rfl, ek, node_label_kdf kdf_role (by decide)]
  intro T' hT' _
  simp only [Label.isCorrupt_join]
  exact .inl (.inr (.inl ⟨a, T, rfl, hf, ranAct_later hT' hran, scRev_later hT' hsc⟩))

theorem chan_pub {cid B m : Bytes} {tr : ProofTrace} (hc : cid.Publishable tr) (hm : m.Publishable tr) :
    chanInv cid B m tr := by
  refine ⟨hc, hm.1, ⟨?_, ?_⟩, fun tr' hle _ => lpub hle hm⟩
  · intro T Ks ncc c p he; subst he
    have := tuple_args_publishable sig_known rfl hm (by simp)
    exact ⟨(this Ks (by simp)).1, this c (by simp), this p (by simp)⟩
  · intro ncc c c' he; subst he
    exact tuple_args_publishable sig_known rfl hm (by simp) c' (by simp)

theorem revInv_sc {acts : List (LAction Action)} : revInv (pub "secureChannel") acts :=
  ⟨fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ h => (pair_ne_pub h.symm).elim, fun _ _ h => (pair_ne_pub h.symm).elim⟩

theorem senc_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Invariant tr)
    (hp : AppPreds.encPredK k (k.usage tr) m tr) : senc(m, k).Publishable tr := by
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, hp⟩)

theorem senc_msg_inv {m k : Bytes} {tr : ProofTrace} (h : senc(m, k).Publishable tr) :
    m.Invariant tr := by
  rw [esenc] at h
  exact (senc_inv h).1

theorem tuple_inv {xs : List Bytes} {tr : ProofTrace} (h : xs ≠ [])
    (hm : ∀ x ∈ xs, x.Invariant tr) : (tuple sig xs).Invariant tr :=
  tuple_Invariant sig_known rfl h hm

theorem tuple_args_inv {xs : List Bytes} {tr : ProofTrace} (h : (tuple sig xs).Invariant tr) :
    ∀ x ∈ xs, x.Invariant tr :=
  tuple_args_Invariant sig_known rfl h

theorem no_ranAct_of_supiOk {trP : ProofTrace} (hinv : trP.Invariant) {S : Bytes}
    (hs : supiOk S trP) : ¬ ranAct trP.erase S := by
  rintro ⟨j, hj⟩
  obtain ⟨_, _, _, hr⟩ := act_inv hinv hj
  have h1 : S.label trP = Label.pub := by
    rw [← Bytes.label.mono S (trP.prefix j) trP (Trace.prefix_le trP j)
      (Bytes.wellFormed_of_invariant _ _ hr.1.1)]
    exact hr.2
  rw [hs.2.2] at h1
  have h2 : (supiLabel S).IsCorrupt Trace.empty = Label.pub.IsCorrupt Trace.empty := by rw [h1]
  have h3 : (supiLabel S).IsCorrupt Trace.empty := by rw [h2]; trivial
  obtain ⟨k, ri, hri, -⟩ := h3
  exact absurd hri (by simp [Trace.EventLoggedAt, Trace.at?, Trace.empty, Trace.length])

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

/-! ## The 35 rules keep the invariant -/

theorem send_ok : RuleInvF send_secure (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.cid σ.A σ.B σ.m))) (by simp [send_secure])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
  intro c hc
  simp only [send_secure, List.mem_singleton] at hc; subst hc
  exact FactInv.inv_later (Fact.Sec σ.cid σ.A σ.B σ.m) _ _ hle h1⟩

theorem receive_ok : RuleInvF receive_secure (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [receive_secure])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
  intro c hc
  simp only [receive_secure, List.mem_singleton] at hc; subst hc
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
    rcases ha with rfl | rfl
    · exact revInv_sc
    · trivial
  · intro c hc
    simp only [secureChannel_compromised_in, List.mem_singleton] at hc; subst hc
    exact chan_pub (lpub hle (hp _ (by simp))) (lpub hle (hp _ (by simp)))⟩

theorem cout_ok : RuleInvF secureChannel_compromised_out (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hc, -, -, hrev⟩ := (h1 : chanInv σ.cid σ.B σ.m tr)
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_singleton] at ha; subst ha
    exact revInv_sc
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho; subst ho
    have hsc : scRev tr'.erase σ.B := ⟨tr.length, _, hlog, by simp [mkInstance, secureChannel_compromised_out]⟩
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨lpub hle hc, hrev tr' hle hsc⟩)⟩

theorem initCN_ok : RuleInvF init_CN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, init_CN, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := fresh_pub (lift3 hle (hfr 0 (by decide)))
  refine ⟨fun c hc => ?_, fun o ho => ?_⟩
  · simp only [init_CN, List.mem_singleton] at hc; subst hc; exact h0
  · simp only [init_CN, List.mem_singleton] at ho; subst ho; exact h0⟩

theorem initRAN_ok : RuleInvF init_RAN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_RAN, List.mem_singleton] at ha; subst ha
    exact ⟨fresh_pub h0, h0.2.1⟩
  · have h0' := fresh_pub (lift3 hle h0)
    have hran : ranAct tr'.erase fr[0] := ⟨tr.length, _, hlog, by simp [mkInstance, init_RAN, init_RAN.RAN_ID]; rfl⟩
    refine ⟨fun c hc => ?_, fun o ho => ?_⟩
    · simp only [init_RAN, List.mem_singleton] at hc; subst hc; exact ⟨h0', hf0, hran⟩
    · simp only [init_RAN, List.mem_singleton] at ho; subst ho; exact h0'⟩

theorem createUE_ok : RuleInvF create_UE (fun _ _ => (fun v => supiLabel v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.CN σ.CN_ID))) (by simp [create_UE])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.CN_ID.Publishable tr := h1
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  refine ⟨by simp [eventInv_mkInstance, create_UE, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [create_UE]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [create_UE, List.mem_singleton] at hc; subst hc
  exact ⟨⟨hf0, h0.1, h0.2.1⟩, lpub hle h1⟩⟩

def ueL (S : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => seafLabel S v, Usage.nothing) else noL

theorem initUE_ok : RuleInvF init_UE (fun σ i => ueL σ.SUPI i) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.UE σ.SUPI σ.CN_ID))) (by simp [init_UE])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hs1, hcn⟩ := (h1 : supiOk σ.SUPI tr ∧ σ.CN_ID.Publishable tr)
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = seafLabel σ.SUPI fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  have h1' : fr[1].Invariant tr ∧ fr[1].label tr = Label.pub ∧ fr[1].HasUsage Usage.nothing tr := hfr 1 (by decide)
  have h2' : fr[2].Invariant tr ∧ fr[2].label tr = Label.pub ∧ fr[2].HasUsage Usage.nothing tr := hfr 2 (by decide)
  have h3' : fr[3].Invariant tr ∧ fr[3].label tr = Label.pub ∧ fr[3].HasUsage Usage.nothing tr := hfr 3 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [init_UE]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun x hx => ?_, fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨rfl, rfl⟩
    · refine ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)), fun x hx => ?_,
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨rfl, rfl⟩
  · have hs' := supiOk_later hle hs1
    have hk : seafOk σ.SUPI fr[0] tr' := ⟨hf0, linv hle h0.1,
      by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
    have hc := fresh_pub (lift3 hle h1')
    have hg := fresh_pub (lift3 hle h2')
    have hp := fresh_pub (lift3 hle h3')
    have hamf := kdf_Inv hk.2.1 hs'.2.1
    have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
    intro c hc'
    simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hs', fr[0], rfl, hk⟩
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact .inr (.inl ⟨fr[0], rfl, hs', hk⟩)
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact ⟨hp, lpub hle hcn, hs'.2.1⟩
    · exact ⟨hkg, hc, (pub_publishable "0" tr').1, hp⟩
    · exact ⟨⟨hs', hk, hk.2.1, hg, rfl⟩, rfl, rfl⟩
    · exact ⟨hamf, hp, KDF fr[0] σ.SUPI, KDF fr[0] σ.SUPI, MAX, rfl, hamf, hamf, (pub_publishable _ _).1⟩⟩

theorem connXn_ok : RuleInvF connect_networks_Xn (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.SRAN_ID))) (by simp [connect_networks_Xn])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.TRAN_ID))) (by simp [connect_networks_Xn])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨h1p, h1f, h1r⟩ := (h1 : σ.SRAN_ID.Publishable tr ∧ isFresh σ.SRAN_ID = true ∧ ranAct tr.erase σ.SRAN_ID)
  obtain ⟨h2p, h2f, h2r⟩ := (h2 : σ.TRAN_ID.Publishable tr ∧ isFresh σ.TRAN_ID = true ∧ ranAct tr.erase σ.TRAN_ID)
  refine ⟨by simp [eventInv_mkInstance, connect_networks_Xn, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [connect_networks_Xn]⟩⟩
  have h1r' := ranAct_later (Trace.erase.mono _ _ hle) h1r
  have h2r' := ranAct_later (Trace.erase.mono _ _ hle) h2r
  intro c hc
  simp only [connect_networks_Xn, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨lpub hle h1p, h1f, h1r', lpub hle h2p, h2f, h2r'⟩
  · exact ⟨lpub hle h2p, h2f, h2r', lpub hle h1p, h1f, h1r'⟩⟩

theorem connN2_ok : RuleInvF connect_networks_N2_N3 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := fresh_pub (hfr 0 (by decide))
  have h1 := fresh_pub (hfr 1 (by decide))
  refine ⟨by simp [eventInv_mkInstance, connect_networks_N2_N3, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [connect_networks_N2_N3]⟩⟩
  intro c hc
  simp only [connect_networks_N2_N3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact lpub hle h0
  · exact lpub hle h1⟩

theorem revSupi_ok : RuleInvF reveal_supi (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym σ.SUPI σ.CN_ID ⟪pub "K_SEAF", σ.K_SEAF⟫)))
    (by simp [reveal_supi])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hs1, -⟩ := (h1 : supiOk σ.SUPI tr ∧ _)
  have hrev : revInv ⟪pub "SUPI", σ.SUPI⟫
      (mkInstance reveal_supi.name (reveal_supi.actions σ fr) (reveal_supi.prems σ fr) hs).actions :=
    ⟨fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact hs1.1,
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun t _ hx => .inl (pair_inj' hx).1.symm⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_supi], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_supi, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hrev
  · intro o ho
    simp only [reveal_supi, List.mem_singleton] at ho; subst ho
    have hs' := supiOk_later hle hs1
    refine ⟨hs'.2.1, ?_⟩
    rw [hs'.2.2]
    intro T hT _
    exact ⟨tr.length, actionAt_later hT ⟨_, hlog, by simp [mkInstance, reveal_supi]⟩⟩⟩

theorem revSeaf_ok : RuleInvF reveal_ltk_k_seaf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym σ.SUPI σ.CN_ID ⟪pub "K_SEAF", σ.K_SEAF⟫)))
    (by simp [reveal_ltk_k_seaf])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, K, hd, hk⟩ := (h1 : supiOk σ.SUPI tr ∧ _)
  have hK : σ.K_SEAF = K := (pair_inj' hd).2
  subst hK
  have hrev : revInv ⟪pub "K_SEAF", σ.K_SEAF⟫
      (mkInstance reveal_ltk_k_seaf.name (reveal_ltk_k_seaf.actions σ fr) (reveal_ltk_k_seaf.prems σ fr) hs).actions :=
    ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact hk.1,
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun t _ hx => .inr (.inl (pair_inj' hx).1.symm)⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_ltk_k_seaf], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_ltk_k_seaf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hrev
  · intro o ho
    simp only [reveal_ltk_k_seaf, List.mem_singleton] at ho; subst ho
    have hk' := seafOk_later hle hk
    refine ⟨hk'.2.1, ?_⟩
    rw [hk'.2.2]
    intro T hT _
    exact ⟨tr.length, actionAt_later hT ⟨_, hlog, by simp [mkInstance, reveal_ltk_k_seaf]⟩⟩⟩

theorem revAmf_ok : RuleInvF reveal_session_key_k_amf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.CN_ID ⟪pub "K_AMF", σ.K_AMF⟫)))
    (by simp [reveal_session_key_k_amf])
  simp only [Prem.fact, stateInv_user] at h1
  rcases h1 with ⟨K, hd, hs1, hk⟩ | ⟨K, hd, -, -⟩ | ⟨K, T, hd, -, -, -, -⟩ | ⟨K, T, hd, -, -, -, -⟩
  · obtain ⟨-, hKamf⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_AMF", σ.K_AMF⟫
        (mkInstance reveal_session_key_k_amf.name (reveal_session_key_k_amf.actions σ fr)
          (reveal_session_key_k_amf.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by
         obtain ⟨-, rfl⟩ := pair_inj' hx
         exact ⟨σ.SUPI, K, hKamf, hk.1, hs1.1, by simp [mkInstance, reveal_session_key_k_amf]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun t _ hx => .inr (.inr (.inl (pair_inj' hx).1.symm))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_amf], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_session_key_k_amf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho
      simp only [reveal_session_key_k_amf, List.mem_singleton] at ho; subst ho
      rw [hKamf]
      exact kdf_rev_pub (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1))
        ⟨tr.length, σ.SUPI, pub "K_AMF", _, hlog, by simp [mkInstance, reveal_session_key_k_amf, hKamf]⟩
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))⟩

theorem revGnb_ok : RuleInvF reveal_session_key_k_gnb (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.RAN_ID ⟪pub "K_gNB", σ.K_gNB⟫)))
    (by simp [reveal_session_key_k_gnb])
  simp only [Prem.fact, stateInv_user] at h1
  rcases h1 with ⟨K, hd, -, -⟩ | ⟨K, hd, hs1, hk⟩ | ⟨K, T, hd, hs1, hk, hfT, hT⟩ | ⟨K, T, hd, hs1, hk, hfT, hT⟩
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · obtain ⟨-, hKg⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_gNB", σ.K_gNB⟫
        (mkInstance reveal_session_key_k_gnb.name (reveal_session_key_k_gnb.actions σ fr)
          (reveal_session_key_k_gnb.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by
         obtain ⟨-, rfl⟩ := pair_inj' hx
         exact ⟨σ.SUPI, K, hk.1, hs1.1, .inl hKg, by simp [mkInstance, reveal_session_key_k_gnb]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun t _ hx => .inr (.inr (.inr (.inl (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_session_key_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho
      simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho; subst ho
      rw [hKg]
      exact kdf_rev_pub (kdf_Inv (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)) (pub_publishable _ _).1)
        ⟨tr.length, σ.SUPI, pub "K_gNB", _, hlog, by simp [mkInstance, reveal_session_key_k_gnb, hKg]⟩
  · obtain ⟨-, hKg⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_gNB", σ.K_gNB⟫
        (mkInstance reveal_session_key_k_gnb.name (reveal_session_key_k_gnb.actions σ fr)
          (reveal_session_key_k_gnb.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by
         obtain ⟨-, rfl⟩ := pair_inj' hx
         exact ⟨σ.SUPI, K, hk.1, hs1.1, .inr (.inl ⟨T, hfT, hKg⟩), by simp [mkInstance, reveal_session_key_k_gnb]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun t _ hx => .inr (.inr (.inr (.inl (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_session_key_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho
      simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho; subst ho
      rw [hKg]
      exact kdf_rev_pub (kdf_Inv (kdf_Inv (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1))
        (pub_publishable _ _).1) (linv hle hT))
        ⟨tr.length, σ.SUPI, pub "K_gNB", _, hlog, by simp [mkInstance, reveal_session_key_k_gnb, hKg]⟩
  · obtain ⟨-, hKg⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_gNB", σ.K_gNB⟫
        (mkInstance reveal_session_key_k_gnb.name (reveal_session_key_k_gnb.actions σ fr)
          (reveal_session_key_k_gnb.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by
         obtain ⟨-, rfl⟩ := pair_inj' hx
         exact ⟨σ.SUPI, K, hk.1, hs1.1, .inr (.inr ⟨T, hfT, hKg⟩), by simp [mkInstance, reveal_session_key_k_gnb]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun t _ hx => .inr (.inr (.inr (.inl (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_session_key_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho
      simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho; subst ho
      have hamf := kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)
      have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
      rw [hKg]
      exact kdf_rev_pub (kdf_Inv (kdf_Inv hamf hkg) (linv hle hT))
        ⟨tr.length, σ.SUPI, pub "K_gNB", _, hlog, by simp [mkInstance, reveal_session_key_k_gnb, hKg]⟩⟩

theorem revNh_ok : RuleInvF reveal_intermediate_key_nh (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Intermediate_key σ.SUPI σ.RAN_ID σ.CN_ID ⟪pub "NH", σ.NH⟫)))
    (by simp [reveal_intermediate_key_nh])
  simp only [Prem.fact, stateInv_user] at h1
  rcases h1 with ⟨K, hd, hs1, hk⟩ | ⟨a, b, c, e, hd, ha, hb, hc, he⟩
  · obtain ⟨-, hNh⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "NH", σ.NH⟫
        (mkInstance reveal_intermediate_key_nh.name (reveal_intermediate_key_nh.actions σ fr)
          (reveal_intermediate_key_nh.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by
         obtain ⟨-, rfl⟩ := pair_inj' hx
         exact .inl ⟨σ.SUPI, K, hk.1, hs1.1, hNh, by simp [mkInstance, reveal_intermediate_key_nh]⟩,
       fun t _ hx => .inr (.inr (.inr (.inr (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a' ha'
      simp only [reveal_intermediate_key_nh, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl <;> exact hrev
    · intro o ho
      simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho; subst ho
      have hamf := kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)
      have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
      rw [hNh]
      exact kdf_rev_pub (kdf_Inv hamf hkg)
        ⟨tr.length, σ.SUPI, pub "NH", _, hlog, by simp [mkInstance, reveal_intermediate_key_nh, hNh]⟩
  · obtain ⟨-, hNh⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "NH", σ.NH⟫
        (mkInstance reveal_intermediate_key_nh.name (reveal_intermediate_key_nh.actions σ fr)
          (reveal_intermediate_key_nh.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact .inr ⟨a, b, c, e, hNh⟩,
       fun t _ hx => .inr (.inr (.inr (.inr (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a' ha'
      simp only [reveal_intermediate_key_nh, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl <;> exact hrev
    · intro o ho
      simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho; subst ho
      rw [hNh]
      exact nh2_pub (linv hle ha) (linv hle hb) (linv hle hc) (linv hle he)⟩

theorem sranHkd_ok : RuleInvF sran_snd_ho_req_hkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SRAN σ.SRAN_ID σ.K_gNB σ.C_RNTI σ.NH σ.NCC σ.PDU_SESSION_ID)))
    (by simp [sran_snd_ho_req_hkd])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Xn σ.SRAN_ID σ.TRAN_ID))) (by simp [sran_snd_ho_req_hkd])
  have h3 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [sran_snd_ho_req_hkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨hkg, hc, -, hp⟩ := (h1 : σ.K_gNB.Invariant tr ∧ _ ∧ _ ∧ _)
  obtain ⟨-, -, -, htp, htf, htr⟩ := (h2 : _ ∧ _ ∧ _ ∧ σ.TRAN_ID.Publishable tr ∧ isFresh σ.TRAN_ID = true ∧ ranAct tr.erase σ.TRAN_ID)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ho_req_hkd, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_snd_ho_req_hkd]⟩⟩
  have hkg' := linv hle hkg
  have htp' := lpub hle htp
  have hks := kdf_Inv hkg' htp'.1
  have htr' := ranAct_later (Trace.erase.mono _ _ hle) htr
  intro c hc'
  simp only [sran_snd_ho_req_hkd, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact ⟨hkg', htp', lpub hle hc, lpub hle h3, lpub hle h0⟩
  · refine ⟨lpub hle h0, tuple_inv (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, htp'.1, hks, (lpub hle h3).1, (lpub hle hc).1, (lpub hle hp).1⟩),
      ⟨fun T Ks ncc cr p he => by
        have hinj := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq, and_true] at hinj
        obtain ⟨-, -, rfl, -, rfl, rfl⟩ := hinj
        exact ⟨hks, lpub hle hc, lpub hle hp⟩,
       fun _ _ _ he => absurd he.symm (fun h => tag_ne (by decide) h)⟩,
      fun tr'' hle2 hsc => tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle2 htp',
          kdf_ran_sc_pub (linv hle2 hkg') (lpub hle2 htp').1 htf (ranAct_later (Trace.erase.mono _ _ hle2) htr') hsc,
          lpub hle2 (lpub hle h3), lpub hle2 (lpub hle hc), lpub hle2 (lpub hle hp)⟩)⟩⟩

theorem sranVkd_ok : RuleInvF sran_snd_ho_req_vkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SRAN σ.SRAN_ID σ.K_gNB σ.C_RNTI σ.NH σ.NCC σ.PDU_SESSION_ID)))
    (by simp [sran_snd_ho_req_vkd])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Xn σ.SRAN_ID σ.TRAN_ID))) (by simp [sran_snd_ho_req_vkd])
  have h3 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [sran_snd_ho_req_vkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨hkg, hc, hnh, hp⟩ := (h1 : σ.K_gNB.Invariant tr ∧ _ ∧ _ ∧ _)
  obtain ⟨-, -, -, htp, htf, htr⟩ := (h2 : _ ∧ _ ∧ _ ∧ σ.TRAN_ID.Publishable tr ∧ isFresh σ.TRAN_ID = true ∧ ranAct tr.erase σ.TRAN_ID)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ho_req_vkd, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_snd_ho_req_vkd]⟩⟩
  have hnh' := linv hle hnh
  have htp' := lpub hle htp
  have hks := kdf_Inv hnh' htp'.1
  have hu := union_pub (lpub hle h3) (pub_publishable "1" tr')
  have htr' := ranAct_later (Trace.erase.mono _ _ hle) htr
  intro c hc'
  simp only [sran_snd_ho_req_vkd, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact ⟨linv hle hkg, htp', lpub hle hc, hu, lpub hle h0⟩
  · refine ⟨lpub hle h0, tuple_inv (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, htp'.1, hks, hu.1, (lpub hle hc).1, (lpub hle hp).1⟩),
      ⟨fun T Ks ncc cr p he => by
        have hinj := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq, and_true] at hinj
        obtain ⟨-, -, rfl, -, rfl, rfl⟩ := hinj
        exact ⟨hks, lpub hle hc, lpub hle hp⟩,
       fun _ _ _ he => absurd he.symm (fun h => tag_ne (by decide) h)⟩,
      fun tr'' hle2 hsc => tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle2 htp',
          kdf_ran_sc_pub (linv hle2 hnh') (lpub hle2 htp').1 htf (ranAct_later (Trace.erase.mono _ _ hle2) htr') hsc,
          lpub hle2 hu, lpub hle2 (lpub hle hc), lpub hle2 (lpub hle hp)⟩)⟩⟩

theorem tranRcv_ok : RuleInvF tran_rcv_ho_req_snd_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h3 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_Xn σ.SRAN_ID σ.TRAN_ID
    ⟪pub "ho_req", σ.TRAN_ID, σ.K_gNB_star, σ.NCC, σ.C_RNTI_current, σ.PDU_SESSION_ID⟫)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h4 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [tran_rcv_ho_req_snd_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3 h4
  obtain ⟨hcid, -, hparts, -⟩ := (h3 : chanInv σ.cid_Xn σ.TRAN_ID _ tr)
  obtain ⟨hks, hcur, hp⟩ := hparts.1 σ.TRAN_ID σ.K_gNB_star σ.NCC σ.C_RNTI_current σ.PDU_SESSION_ID rfl
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_ho_req_snd_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_rcv_ho_req_snd_ack]⟩⟩
  intro c hc
  simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨linv hle hks, lpub hle h0, lpub hle hp, lpub hle hcid⟩
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h1
  · exact chan_pub (lpub hle hcid) (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle h4, lpub hle hcur, lpub hle h0⟩))⟩

theorem sranAck_ok : RuleInvF sran_rcv_ho_req_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.C_RNTI σ.NCC
    σ.cid_Xn))) (by simp [sran_rcv_ho_req_ack])
  have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_Xn σ.TRAN_ID σ.SRAN_ID
    ⟪pub "ho_req_ack", σ.NCC, σ.C_RNTI, σ.C_RNTI_new⟫))) (by simp [sran_rcv_ho_req_ack])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hkg, ht, -, hncc, hcid⟩ := (h1 : σ.K_gNB.Invariant tr ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨-, -, hparts, -⟩ := (h2 : chanInv σ.cid_Xn σ.SRAN_ID _ tr)
  have hcn := hparts.2 σ.NCC σ.C_RNTI σ.C_RNTI_new rfl
  refine ⟨by simp [eventInv_mkInstance, sran_rcv_ho_req_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_rcv_ho_req_ack]⟩⟩
  intro c hc
  simp only [sran_rcv_ho_req_ack, List.mem_singleton] at hc; subst hc
  exact ⟨linv hle hkg, lpub hle ht, lpub hle hcn, lpub hle hncc, lpub hle hcid⟩⟩

theorem sranInit_ok : RuleInvP sran_snd_ran_init_and_sn_status_transfer (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.C_RNTI_new
    σ.NCC σ.cid_Xn))) (by simp [sran_snd_ran_init_and_sn_status_transfer])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hkg, ht, hcn, hncc, hcid⟩ := (h1 : σ.K_gNB.Invariant tr ∧ _ ∧ _ ∧ _ ∧ _)
  have hln : hs.length = 1 := by simpa [sran_snd_ran_init_and_sn_status_transfer] using hlen
  have hst0 : (tr.erase.at? hs[0] : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_3_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.C_RNTI_new σ.NCC σ.cid_Xn)⟩ := by
    have := hst (Prem.linear (LFact.user (Fact.St_3_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.C_RNTI_new σ.NCC σ.cid_Xn)), hs[0])
      (by
        match hs, hln with
        | [u0], _ => simp [sran_snd_ran_init_and_sn_status_transfer])
    simpa [Prem.fact] using this
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ran_init_and_sn_status_transfer, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [sran_snd_ran_init_and_sn_status_transfer, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact lpub hle hcid
    · exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "sn_status_transfer" tr')
  · intro o ho
    simp only [sran_snd_ran_init_and_sn_status_transfer, List.mem_singleton] at ho; subst ho
    refine senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle ht, lpub hle hncc, lpub hle hcn⟩)) (linv hle hkg) ?_
    refine ⟨fun T ncc crnti hm => ?_, fun hm => (pair_ne_pub hm).elim, fun g hm => (tag_ne (by decide) hm).elim⟩
    have hinj := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, rfl, rfl, rfl⟩ := hinj
    exact sranSentHoInit_later (Trace.erase.mono _ _ hle) ⟨hs[0], σ.SRAN_ID, σ.K_gNB_star, σ.cid_Xn, hst0⟩⟩

theorem ueHkd_ok : RuleInvF ue_rcv_ran_init_hkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have hfT : isFresh σ.TRAN_ID = true := by simpa [ue_rcv_ran_init_hkd] using hwf.2.2.2.2.2.2.2.2.2.2.1
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB
    σ.NH σ.NCC σ.SRAN_ID))) (by simp [ue_rcv_ran_init_hkd])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_init", σ.TRAN_ID, σ.NCC, σ.C_RNTI_new⟫,
    σ.K_gNB))) (by simp [ue_rcv_ran_init_hkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨⟨hs1, hk, hk0, hg, hKamf⟩, hKg, hNh⟩ := h1
  have hm := senc_msg_inv h3
  have ht := tuple_args_inv hm σ.TRAN_ID (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [ue_rcv_ran_init_hkd]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ran_init_hkd, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)), fun x hx => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx
      refine ⟨hKamf, fun t hbind => ?_⟩
      simp only [ue_rcv_ran_init_hkd, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hbind
      rcases hbind with ⟨a', ha', he⟩
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at he; done)
      simp only [LAction.user.injEq, Action.Bind.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨σ.TRAN_ID, rfl, .inl hKg⟩
    · refine ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)), fun r hr => ?_,
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hr
      exact ⟨σ.SUPI, σ.K_SEAF, by rw [hKg, hKamf], hs1, hk, by simp [ue_rcv_ran_init_hkd]⟩
  · have hrun : ActionAt tr'.erase tr.length
        (LAction.user (Action.Running σ.SUPI σ.TRAN_ID
          ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", ue_rcv_ran_init_hkd.K_gNB_star σ fr⟫⟫)) :=
      ⟨_, hlog, by simp [mkInstance, ue_rcv_ran_init_hkd]⟩
    intro c hc
    simp only [ue_rcv_ran_init_hkd, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨⟨supiOk_later hle hs1, seafOk_later hle hk, linv hle hk0, lpub hle hg, hKamf⟩,
        hfT, linv hle ht, .inl (by simp only [ue_rcv_ran_init_hkd.K_gNB_star, hKg])⟩, tr.length, hrun⟩
    · exact .inr (.inr (.inl ⟨σ.K_SEAF, σ.TRAN_ID,
        by simp only [ue_rcv_ran_init_hkd.K_gNB_star, hKg, hKamf], supiOk_later hle hs1,
        seafOk_later hle hk, hfT, linv hle ht⟩))⟩

theorem ueVkd_ok : RuleInvF ue_rcv_ran_init_vkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have hfT : isFresh σ.TRAN_ID = true := by simpa [ue_rcv_ran_init_vkd] using hwf.2.2.2.2.2.2.2.2.2.2.1
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB
    σ.NH σ.NCC σ.SRAN_ID))) (by simp [ue_rcv_ran_init_vkd])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_init", σ.TRAN_ID,
    union(σ.NCC, pub "1"), σ.C_RNTI_new⟫, σ.K_gNB))) (by simp [ue_rcv_ran_init_vkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨⟨hs1, hk, hk0, hg, hKamf⟩, hKg, hNh⟩ := h1
  have hm := senc_msg_inv h3
  have ht := tuple_args_inv hm σ.TRAN_ID (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [ue_rcv_ran_init_vkd]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ran_init_vkd, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)), fun x hx => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx
      refine ⟨hKamf, fun t hbind => ?_⟩
      simp only [ue_rcv_ran_init_vkd, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hbind
      rcases hbind with ⟨a', ha', he⟩
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at he; done)
      simp only [LAction.user.injEq, Action.Bind.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨σ.TRAN_ID, rfl, .inr (by simp only [ue_rcv_ran_init_vkd.NH_fresh, hNh, hKg])⟩
    · refine ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)), fun r hr => ?_,
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hr
      exact ⟨σ.SUPI, σ.K_SEAF, by rw [hKg, hKamf], hs1, hk, by simp [ue_rcv_ran_init_vkd]⟩
  · have hrun : ActionAt tr'.erase tr.length
        (LAction.user (Action.Running σ.SUPI σ.TRAN_ID
          ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", ue_rcv_ran_init_vkd.K_gNB_star σ fr⟫⟫)) :=
      ⟨_, hlog, by simp [mkInstance, ue_rcv_ran_init_vkd]⟩
    intro c hc
    simp only [ue_rcv_ran_init_vkd, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨⟨supiOk_later hle hs1, seafOk_later hle hk, linv hle hk0, lpub hle hg, hKamf⟩,
        hfT, linv hle ht, .inr (by simp only [ue_rcv_ran_init_vkd.K_gNB_star, ue_rcv_ran_init_vkd.NH_fresh, hNh, hKg])⟩,
        tr.length, hrun⟩
    · exact .inr (.inr (.inr ⟨σ.K_SEAF, σ.TRAN_ID,
        by simp only [ue_rcv_ran_init_vkd.K_gNB_star, ue_rcv_ran_init_vkd.NH_fresh, hNh, hKg, hKamf],
        supiOk_later hle hs1, seafOk_later hle hk, hfT, linv hle ht⟩))⟩

theorem ueStar_ks_Inv {S guti K0 K Kamf Ks T : Bytes} {tr : ProofTrace}
    (h : ueStar S guti K0 K Kamf Ks T tr) : Ks.Invariant tr := by
  obtain ⟨⟨hs, hk, -, -, rfl⟩, -, ht, hks⟩ := h
  have hamf := kdf_Inv hk.2.1 hs.2.1
  have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr).1
  rcases hks with rfl | rfl
  · exact kdf_Inv hkg ht
  · exact kdf_Inv (kdf_Inv hamf hkg) ht

theorem ueCompl_ok : RuleInvF ue_snd_ran_completion (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
    σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID))) (by simp [ue_snd_ran_completion])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hstar, j, hj⟩ := h1
  refine ⟨by simp [eventInv_mkInstance, ue_snd_ran_completion, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_snd_ran_completion, List.mem_singleton] at hc; subst hc
    exact ueStar_later hle hstar
  · intro o ho
    simp only [ue_snd_ran_completion, List.mem_singleton] at ho; subst ho
    refine senc_pub (by simpa [tuple] using pub_publishable "RRCReconfigurationComplete" tr')
      (ueStar_ks_Inv (ueStar_later hle hstar)) ?_
    refine ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun _ => ?_, fun _ hm => (pair_ne_pub hm.symm).elim⟩
    exact ⟨σ.SUPI, σ.TRAN_ID, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩⟩

theorem tranSn_ok : RuleInvF tran_rcv_sn_status_transfer_and_ran_completion (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI
    σ.PDU_SESSION_ID σ.NCC σ.cid_Xn))) (by simp [tran_rcv_sn_status_transfer_and_ran_completion])
  have h2 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [tran_rcv_sn_status_transfer_and_ran_completion])
  simp only [Prem.fact, stateInv_user] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_sn_status_transfer_and_ran_completion, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [tran_rcv_sn_status_transfer_and_ran_completion]⟩⟩
  intro c hc
  simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨a, b, d, e⟩ := (h1 : σ.K_gNB_star.Invariant tr ∧ _ ∧ _ ∧ _)
    exact ⟨linv hle a, lpub hle b, lpub hle d, lpub hle e⟩
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h2⟩

theorem tranN2_ok : RuleInvF tran_snd_n2_path_switch_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI
    σ.PDU_SESSION_ID σ.NCC σ.cid_Xn))) (by simp [tran_snd_n2_path_switch_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_snd_n2_path_switch_req])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨a, b, d, e⟩ := (h1 : σ.K_gNB_star.Invariant tr ∧ σ.C_RNTI.Publishable tr ∧ _ ∧ _)
  have h2 : σ.cid_N2.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, tran_snd_n2_path_switch_req, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_snd_n2_path_switch_req]⟩⟩
  intro c hc
  simp only [tran_snd_n2_path_switch_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨linv hle a, lpub hle b, lpub hle e⟩
  · exact chan_pub (lpub hle h2) (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle d⟩))⟩

theorem cnN2_ok : RuleInvF cn_rcv_n2_path_switch_req_snd_n3_end_marker (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.PDU_SESSION_ID σ.NH σ.NCC
    σ.SRAN_ID))) (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
  have h2 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.N3 σ.cid_N3 σ.SRAN_ID σ.CN_ID)))
    (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
  simp only [Prem.fact, stateInv_user] at h1 h2 h4
  have h4 : σ.cid_N3.Publishable tr := h4
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_n2_path_switch_req_snd_n3_end_marker, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker]⟩⟩
  intro c hc
  simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨a, b, x, y, z, hnh, hx, hy, hz⟩ := h1
    exact ⟨linv hle a, lpub hle b, x, y, z, hnh, linv hle hx, linv hle hy, linv hle hz⟩
  · exact chan_pub (lpub hle h4) (by simpa [tuple] using pub_publishable "n3_end_marker" tr')
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h2⟩

theorem sranN3_ok : RuleInvF sran_fwd_n3_end_marker (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.cid_Xn)))
    (by simp [sran_fwd_n3_end_marker])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.cid_Xn.Publishable tr := h1
  refine ⟨by simp [eventInv_mkInstance, sran_fwd_n3_end_marker, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_fwd_n3_end_marker]⟩⟩
  intro c hc
  simp only [sran_fwd_n3_end_marker, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact lpub hle h1
  · exact chan_pub (lpub hle h1) (by simpa [tuple] using pub_publishable "n3_end_marker" tr')⟩

theorem cnAck_ok : RuleInvF cn_snd_n2_path_switch_req_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.PDU_SESSION_ID σ.NH σ.NCC
    σ.SRAN_ID))) (by simp [cn_snd_n2_path_switch_req_ack])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [cn_snd_n2_path_switch_req_ack])
  have h3 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_snd_n2_path_switch_req_ack])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [cn_snd_n2_path_switch_req_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3 h5
  obtain ⟨hamf, -, x, y, z, hNh, hx, hy, hz⟩ := h1
  have h2 : σ.cid_N2.Publishable tr := h2
  obtain ⟨-, hcn, hs1⟩ := (h3 : σ.PDU_SESSION_ID.Publishable tr ∧ _ ∧ _)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, cn_snd_n2_path_switch_req_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [cn_snd_n2_path_switch_req_ack]⟩⟩
  have hnf := nh2_pub (linv hle hamf) (linv hle hx) (linv hle hy) (linv hle hz)
  have hu := union_pub (lpub hle h5) (pub_publishable "1" tr')
  intro c hc
  simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨linv hle hamf, lpub hle h0⟩
  · exact .inr ⟨σ.K_AMF, x, y, z, by simp only [cn_snd_n2_path_switch_req_ack.NH_fresh, hNh],
      linv hle hamf, linv hle hx, linv hle hy, linv hle hz⟩
  · exact ⟨lpub hle h0, lpub hle hcn, linv hle hs1⟩
  · exact chan_pub (lpub hle h2) (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, by simp only [cn_snd_n2_path_switch_req_ack.NH_fresh, hNh]; exact hnf, hu⟩))⟩

theorem tranRel_ok : RuleInvF tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI σ.NCC
    σ.cid_Xn))) (by simp [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨a, b, d⟩ := (h1 : σ.K_gNB_star.Invariant tr ∧ σ.C_RNTI.Publishable tr ∧ σ.cid_Xn.Publishable tr)
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources,
    ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources]⟩⟩
  intro c hc
  simp only [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨linv hle a, lpub hle b, lpub hle d⟩
  · exact chan_pub (lpub hle d) (by simpa [tuple] using pub_publishable "release_resources" tr')⟩

theorem sranRel_ok : RuleInvF sran_receve_release_resources (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, sran_receve_release_resources, ActInv.inv], fun tr' hle _ _ =>
    ⟨by simp [sran_receve_release_resources], by simp [sran_receve_release_resources]⟩⟩⟩

theorem ueReg_ok : RuleInvF ue_snd_registration_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
    σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID))) (by simp [ue_snd_registration_req])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ueStar σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_snd_registration_req, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals try trivial
    exact h1.1.2.2.2.1
  · intro c hc
    simp only [ue_snd_registration_req, List.mem_singleton] at hc; subst hc
    exact ueStar_later hle h1
  · intro o ho
    simp only [ue_snd_registration_req, List.mem_singleton] at ho; subst ho
    have hg : σ.«5G_GUTI».Publishable tr' := lpub hle h1.1.2.2.2.1
    refine senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hg⟩)) (ueStar_ks_Inv (ueStar_later hle h1)) ?_
    refine ⟨fun _ _ _ hm => (tag_ne (by decide) hm).elim, fun hm => (pair_ne_pub hm).elim, fun g hm => ?_⟩
    obtain ⟨-, rfl⟩ := pair_inj' hm
    exact ⟨tr.length, _, hlog, by simp [mkInstance, ue_snd_registration_req]⟩⟩

theorem tranReg_ok : RuleInvF tran_fwd_registration_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI σ.NH σ.NCC
    σ.cid_Xn))) (by simp [tran_fwd_registration_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_fwd_registration_req])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "MRU", σ.«5G_GUTI»⟫, σ.K_gNB_star)))
    (by simp [tran_fwd_registration_req])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨-, hc, -⟩ := (h1 : σ.K_gNB_star.Invariant tr ∧ σ.C_RNTI.Publishable tr ∧ _)
  have h2 : σ.cid_N2.Publishable tr := h2
  have hm : ⟪pub "MRU", σ.«5G_GUTI»⟫.Publishable tr := by
    rw [esenc] at h3
    rcases (senc_inv h3).2 with ⟨-, hpred⟩ | ⟨hmp, -⟩
    · obtain ⟨j, hj⟩ := hpred.2.2 σ.«5G_GUTI» rfl
      obtain ⟨_, _, _, hg⟩ := act_inv hinv hj
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub (Trace.prefix_le tr j) hg⟩)
    · exact hmp
  refine ⟨by simp [eventInv_mkInstance, tran_fwd_registration_req, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_fwd_registration_req]⟩⟩
  intro c hc'
  simp only [tran_fwd_registration_req, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact lpub hle hc
  · exact chan_pub (lpub hle h2) (lpub hle hm)⟩

theorem cnReg_ok : RuleInvF cn_rcv_registration_req_registration_accept (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.PDU_SESSION_ID σ.NH σ.NCC
    σ.TRAN_ID))) (by simp [cn_rcv_registration_req_registration_accept])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hamf, hp⟩ := (h1 : σ.K_AMF.Invariant tr ∧ σ.PDU_SESSION_ID.Publishable tr)
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_registration_req_registration_accept, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [cn_rcv_registration_req_registration_accept, List.mem_singleton] at hc; subst hc
    exact lpub hle hp
  · intro o ho
    simp only [cn_rcv_registration_req_registration_accept, List.mem_singleton] at ho; subst ho
    refine senc_pub (by simpa [tuple] using pub_publishable "registration_accept" tr') (linv hle hamf) ?_
    exact ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun hm => absurd hm (pub_ne (by decide)),
      fun _ hm => (pair_ne_pub hm.symm).elim⟩⟩

theorem ueAccept_ok : RuleInvF ue_rcv_registration_accept (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
    σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID))) (by simp [ue_rcv_registration_accept])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.UE σ.SUPI σ.CN_ID))) (by simp [ue_rcv_registration_accept])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨⟨hs1, hk, hk0, hg, hKamf⟩, hfT, hT, hks⟩ := h1
  have hcn : σ.CN_ID.Publishable tr := (h2 : _ ∧ _).2
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [ue_rcv_registration_accept]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_registration_accept, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
    · refine ⟨fun q h => ?_, fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' h
      exact ⟨σ.SUPI, σ.K_SEAF, hKamf, hs1, hk, by simp [ue_rcv_registration_accept]⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun r h => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' h
      exact ⟨σ.SUPI, σ.K_SEAF, σ.TRAN_ID, hs1, hk, hfT, hT, by rw [← hKamf]; exact hks,
        by simp [ue_rcv_registration_accept], by simp [ue_rcv_registration_accept]⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
  · intro c hc
    simp only [ue_rcv_registration_accept, List.mem_singleton] at hc; subst hc
    exact ⟨supiOk_later hle hs1, linv hle hk0, lpub hle hg, lpub hle hcn⟩⟩

theorem nextHo_ok : RuleInvF init_next_handover (fun σ _ => (fun v => seafLabel σ.SUPI v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_5_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI)))
    (by simp [init_next_handover])
  have h2 := hprems (Prem.linear (LFact.user (Fact.St_5_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.TRAN_ID σ.CN_ID)))
    (by simp [init_next_handover])
  have h3 := hprems (Prem.linear (LFact.user (Fact.St_4_CN σ.CN_ID σ.PDU_SESSION_ID σ.TRAN_ID)))
    (by simp [init_next_handover])
  have h4 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.TRAN_ID)))
    (by simp [init_next_handover])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3 h4
  have hc : σ.C_RNTI.Publishable tr := h1
  obtain ⟨hs1, hk0, hg, hcn⟩ := (h2 : supiOk σ.SUPI tr ∧ _ ∧ _ ∧ _)
  have hp : σ.PDU_SESSION_ID.Publishable tr := h3
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = seafLabel σ.SUPI fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [init_next_handover]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_next_handover, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun x hx => ?_, fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨rfl, rfl⟩
    · refine ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)), fun x hx => ?_,
        fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨rfl, rfl⟩
  · have hs' := supiOk_later hle hs1
    have hk : seafOk σ.SUPI fr[0] tr' := ⟨hf0, linv hle h0.1,
      by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
    have hamf := kdf_Inv hk.2.1 hs'.2.1
    have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
    have hnh := kdf_Inv hamf hkg
    intro c hc'
    simp only [init_next_handover, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hs', fr[0], rfl, hk⟩
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact .inr (.inl ⟨fr[0], rfl, hs', hk⟩)
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact ⟨lpub hle hp, lpub hle hcn, hs'.2.1⟩
    · exact ⟨hkg, lpub hle hc, hnh, lpub hle hp⟩
    · exact ⟨⟨hs', hk, linv hle hk0, lpub hle hg, rfl⟩, rfl, rfl⟩
    · exact ⟨hamf, lpub hle hp, KDF fr[0] σ.SUPI, KDF fr[0] σ.SUPI, MAX, rfl, hamf, hamf, (pub_publishable _ _).1⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_ok.toP⟩
  · exact ⟨_, receive_ok.toP⟩
  · exact ⟨_, cin_ok.toP⟩
  · exact ⟨_, cout_ok.toP⟩
  · exact ⟨_, initCN_ok.toP⟩
  · exact ⟨_, initRAN_ok.toP⟩
  · exact ⟨_, createUE_ok.toP⟩
  · exact ⟨_, initUE_ok.toP⟩
  · exact ⟨_, connXn_ok.toP⟩
  · exact ⟨_, connN2_ok.toP⟩
  · exact ⟨_, revSupi_ok.toP⟩
  · exact ⟨_, revSeaf_ok.toP⟩
  · exact ⟨_, revAmf_ok.toP⟩
  · exact ⟨_, revGnb_ok.toP⟩
  · exact ⟨_, revNh_ok.toP⟩
  · exact ⟨_, sranHkd_ok.toP⟩
  · exact ⟨_, sranVkd_ok.toP⟩
  · exact ⟨_, tranRcv_ok.toP⟩
  · exact ⟨_, sranAck_ok.toP⟩
  · exact ⟨_, sranInit_ok⟩
  · exact ⟨_, ueHkd_ok.toP⟩
  · exact ⟨_, ueVkd_ok.toP⟩
  · exact ⟨_, ueCompl_ok.toP⟩
  · exact ⟨_, tranSn_ok.toP⟩
  · exact ⟨_, tranN2_ok.toP⟩
  · exact ⟨_, cnN2_ok.toP⟩
  · exact ⟨_, sranN3_ok.toP⟩
  · exact ⟨_, cnAck_ok.toP⟩
  · exact ⟨_, tranRel_ok.toP⟩
  · exact ⟨_, sranRel_ok.toP⟩
  · exact ⟨_, ueReg_ok.toP⟩
  · exact ⟨_, tranReg_ok.toP⟩
  · exact ⟨_, cnReg_ok.toP⟩
  · exact ⟨_, ueAccept_ok.toP⟩
  · exact ⟨_, nextHo_ok.toP⟩

/-! ## Decoding corrupt key labels -/

theorem k_amf_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF K S).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫)))) := by
  rw [show KDF K S = app sig "KDF" [K, S] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hKc, hSc, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨a, T, heq, -, hran, -⟩ | ⟨a, b, c, d, heq⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2 t (app sig "KDF" [K, S]) rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', he, -, -, hmem⟩ := hrev.2.2.1 _ rfl
        obtain ⟨rfl, rfl⟩ := kdf_inj he
        exact .inl ⟨j, ri, hri, hmem⟩
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, -, he⟩ | ⟨T, -, he⟩
        · have hS := (kdf_inj he).2
          have hf := hs.1
          rw [hS, pub_not_fresh] at hf; exact absurd hf (by decide)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
      · rcases hrev.2.2.2.2.1 _ rfl with ⟨S', K', -, -, he, -⟩ | ⟨a, b, c, d, he⟩
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hs.1)
    · simp only [List.cons.injEq, and_true] at heq
      obtain ⟨-, rfl⟩ := heq
      exact absurd hran (no_ranAct_of_supiOk hinv hs)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 (fresh_ne_kdf hs.1)
  · rw [hk.2.2] at hKc
    rw [hs.2.2] at hSc
    exact .inr ⟨hKc, hSc⟩

theorem k_gnb_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF (KDF K S) MAX).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_gNB", KDF (KDF K S) MAX⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫)))) := by
  rw [show KDF (KDF K S) MAX = app sig "KDF" [KDF K S, MAX] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hamf_c, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨a, T, heq, hfT, -, -⟩ | ⟨a, b, c, d, heq⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', he, hfK', -, -⟩ := hrev.2.2.1 _ rfl
        exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
      · obtain ⟨S', K', hfK', -, hform, hmem⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, hfT, he⟩ | ⟨T, hfT, he⟩
        · obtain ⟨h1, -⟩ := kdf_inj he
          obtain ⟨rfl, rfl⟩ := kdf_inj h1
          exact .inl ⟨j, ri, hri, hmem⟩
        · have h2 := (kdf_inj he).2
          rw [← h2, pub_not_fresh] at hfT; exact absurd hfT (by decide)
        · have h2 := (kdf_inj he).2
          rw [← h2, pub_not_fresh] at hfT; exact absurd hfT (by decide)
      · rcases hrev.2.2.2.2.1 _ rfl with ⟨S', K', -, -, he, -⟩ | ⟨a, b, c, d, he⟩
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
    · simp only [List.cons.injEq, and_true] at heq
      rw [← heq.2, pub_not_fresh] at hfT; exact absurd hfT (by decide)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 kdf_ne_pub.symm
  · exact .inr (k_amf_corrupt hinv hs hk hamf_c)

theorem nh1_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF (KDF K S) (KDF (KDF K S) MAX)).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "NH", KDF (KDF K S) (KDF (KDF K S) MAX)⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫)))) := by
  rw [show KDF (KDF K S) (KDF (KDF K S) MAX) = app sig "KDF" [KDF K S, KDF (KDF K S) MAX] from rfl,
    ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hamf_c, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨a, T, heq, hfT, -, -⟩ | ⟨a, b, c, d, heq⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', he, hfK', -, -⟩ := hrev.2.2.1 _ rfl
        exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, hfT, he⟩ | ⟨T, hfT, he⟩
        · exact absurd (kdf_inj he).2 kdf_ne_pub
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT |>.symm)
      · rcases hrev.2.2.2.2.1 _ rfl with ⟨S', K', -, -, he, hmem⟩ | ⟨a, b, c, d, he⟩
        · obtain ⟨h1, -⟩ := kdf_inj he
          obtain ⟨rfl, rfl⟩ := kdf_inj h1
          exact .inl ⟨j, ri, hri, hmem⟩
        · exact absurd (kdf_inj (kdf_inj he).2).2 kdf_ne_pub.symm
    · simp only [List.cons.injEq, and_true] at heq
      rw [← heq.2, kdf_not_fresh] at hfT; exact absurd hfT (by decide)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd (kdf_inj heq.2).2 kdf_ne_pub.symm
  · exact .inr (k_amf_corrupt hinv hs hk hamf_c)

theorem k_gnb_star_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K T t : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP) (hfT : isFresh T = true)
    (ht : t = KDF (KDF K S) MAX ∨ t = KDF (KDF K S) (KDF (KDF K S) MAX))
    (hc : ((KDF t T).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_gNB", KDF t T⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫)))) ∨
    (∃ n k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪n, t⟫))) ∨
    scRev trP.erase T := by
  rw [show KDF t T = app sig "KDF" [t, T] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨ht_c, -⟩
  · rcases hlab with ⟨j, X, tag, hj⟩ | ⟨a, T', heq, -, -, hsc⟩ | ⟨a, b, c, d, heq⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2 tag _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', he, hfK', -, -⟩ := hrev.2.2.1 _ rfl
        rcases ht with rfl | rfl <;> exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
      · obtain ⟨S', K', hfK', -, hform, hmem⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | ⟨T', -, he⟩ | ⟨T', -, he⟩
        · have h2 := (kdf_inj he).2
          rw [h2, pub_not_fresh] at hfT; exact absurd hfT (by decide)
        · obtain ⟨h1, rfl⟩ := kdf_inj he
          rcases ht with rfl | rfl
          · obtain ⟨h1', -⟩ := kdf_inj h1
            obtain ⟨rfl, rfl⟩ := kdf_inj h1'
            exact .inl ⟨j, ri, hri, hmem⟩
          · exact absurd (kdf_inj h1).2 kdf_ne_pub
        · obtain ⟨h1, rfl⟩ := kdf_inj he
          rcases ht with rfl | rfl
          · exact absurd (kdf_inj h1).2 kdf_ne_pub.symm
          · obtain ⟨h1', -⟩ := kdf_inj h1
            obtain ⟨rfl, rfl⟩ := kdf_inj h1'
            exact .inl ⟨j, ri, hri, hmem⟩
      · rcases hrev.2.2.2.2.1 _ rfl with ⟨S', K', -, -, he, -⟩ | ⟨a, b, c, d, he⟩
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT)
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT)
    · simp only [List.cons.injEq, and_true] at heq
      obtain ⟨-, rfl⟩ := heq
      exact .inr (.inr (.inr (.inr hsc)))
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 (fresh_ne_kdf hfT)
  · rcases ht with rfl | rfl
    · rcases k_gnb_corrupt hinv hs hk ht_c with h1 | h2 | h3
      · exact .inr (.inr (.inr (.inl ⟨pub "K_gNB", h1⟩)))
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl h3))
    · rcases nh1_corrupt hinv hs hk ht_c with h1 | h2 | h3
      · exact .inr (.inr (.inr (.inl ⟨pub "NH", h1⟩)))
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl h3))

end KeyInv

end «5G_xn_handover»

