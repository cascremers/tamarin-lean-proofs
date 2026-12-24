/-
  Shared Bob DyLean invariant (`RuleInvR pduUnique`) and helper lemmas for the remaining nine
  security lemmas of `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`:
  `secret_supi`, `secret_k_seaf`, `secret_k_amf`, `secret_k_gnb`, `secret_k_gnb_star`,
  `injectiveagreement_ue_cn_k_amf`, `injectiveagreement_cn_ue_k_amf`,
  `injectiveagreement_ue_tran_k_gnb_star`, and `injectiveagreement_tran_ue_k_gnb_star`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

namespace KeyInv

#tamarin_proof_traces roles [("KDF", Tamarin.Role.kdf)]

#tamarin_disjointness

/-! ## Term shorthands and predicates -/

abbrev KDF (a b : Bytes) : Bytes := KDF(a, b)
abbrev MAX : Bytes := pub "MAX_NAS_COUNT"
abbrev K01 : Bytes := pub "0x01"

/-- `X`'s secure channels were compromised. -/
def scRev (tr : ExecTrace) (X : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Rev X (pub "secureChannel")))

theorem scRev_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {X : Bytes} (h : scRev tr1 X) :
    scRev tr2 X :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- `S` has a PDU session created with core network `C`. -/
def ueCnAct (tr : ExecTrace) (S C : Bytes) : Prop :=
  ∃ j p R, ActionAt tr j (LAction.user (Action.CreatePDUSession p ⟪C, S, R⟫))

theorem ueCnAct_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {S C : Bytes} (h : ueCnAct tr1 S C) :
    ueCnAct tr2 S C :=
  let ⟨j, p, R, hj⟩ := h; ⟨j, p, R, actionAt_later hle hj⟩

/-- Uniqueness of `CreatePDUSession` arguments per session ID (prefix-closed and true on all
    reachable traces). -/
def pduUnique (tr : ExecTrace) : Prop :=
  ∀ p q r i j, ActionAt tr i (LAction.user (Action.CreatePDUSession p q)) →
    ActionAt tr j (LAction.user (Action.CreatePDUSession p r)) → q = r

theorem pduUnique_prefixClosed : PrefixClosed pduUnique :=
  fun _ _ hle h p q r i j hi hj => h p q r i j (actionAt_later hle hi) (actionAt_later hle hj)

/-- The label of a home network secret key `~sk_HN`. -/
def skHnLabel (sk : Bytes) : Label where
  IsCorrupt tr := ∃ j X, ActionAt tr j (LAction.user (Action.Rev X ⟪pub "SK_HN", sk⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, X, h⟩ => ⟨j, X, actionAt_later hle h⟩

/-- The label of a SUPI: corrupt when directly revealed, or when sent in a SUCI under a
    compromised `~sk_HN`. -/
def supiLabel (S : Bytes) : Label where
  IsCorrupt tr :=
    (∃ j, ActionAt tr j (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫))) ∨
    (∃ j k X sk, ActionAt tr j (LAction.user (Action.SendSUCI S sk)) ∧
      ActionAt tr k (LAction.user (Action.Rev X ⟪pub "SK_HN", sk⟫)))
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩)
      (fun ⟨j, k, X, sk, hj, hk⟩ => ⟨j, k, X, sk, actionAt_later hle hj, actionAt_later hle hk⟩)

/-- The label of a `K_SEAF`: corrupt once revealed to its UE. -/
def seafLabel (S K : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The label of a key derivation `KDF(args)`:
    1. explicitly revealed via `Rev(X, <t, KDF(args)>)`;
    2. `K_gNB_new = KDF(KDF(KDF(K, S), "0x01"), MAX)` sent on N2 by `C` whose secure channel was
       compromised;
    3. `NH_1 = KDF(KDF(K, S), KDF(KDF(K, S), KDF(KDF(K, S), MAX)))` sent on N2 by `C` whose secure
       channel was compromised. -/
def kdfLabelN2 (args : List Bytes) : Label where
  IsCorrupt tr :=
    (∃ j X t, ActionAt tr j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) ∨
    (∃ K S C, args = [KDF (KDF K S) K01, MAX] ∧ ueCnAct tr S C ∧ scRev tr C) ∨
    (∃ K S C, args = [KDF K S, KDF (KDF K S) (KDF (KDF K S) MAX)] ∧ ueCnAct tr S C ∧ scRev tr C)
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (fun ⟨j, X, t, hj⟩ => ⟨j, X, t, actionAt_later hle hj⟩)
      (fun h => h.imp
        (fun ⟨K, S, C, he, hu, hs⟩ => ⟨K, S, C, he, ueCnAct_later hle hu, scRev_later hle hs⟩)
        (fun ⟨K, S, C, he, hu, hs⟩ => ⟨K, S, C, he, ueCnAct_later hle hu, scRev_later hle hs⟩))

/-- Witness that an S-RAN forwarded `ho_cmd` under `Kg`, having read `St_2_SRAN` and `RcvS ho_cmd`. -/
def sranFwdHoCmd (tr : ExecTrace) (Kg ncc flag T : Bytes) : Prop :=
  ∃ i1 i2 S pdu cid C t2stc,
    (tr.at? i1 : Option (StE Fact)) = some ⟨LFact.user (Fact.St_2_SRAN S Kg T pdu)⟩ ∧
    (tr.at? i2 : Option (StE Fact)) =
      some ⟨LFact.user (Fact.RcvS cid C S ⟪pub "ho_cmd", ncc, ⟪pub "NASC", flag⟫, t2stc, pdu⟫)⟩

theorem sranFwdHoCmd_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {Kg ncc flag T : Bytes}
    (h : sranFwdHoCmd tr1 Kg ncc flag T) : sranFwdHoCmd tr2 Kg ncc flag T := by
  obtain ⟨i1, i2, S, pdu, cid, C, t2stc, h1, h2⟩ := h
  have m1 := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i1 hle
  have m2 := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 i2 hle
  rw [h1] at m1; rw [h2] at m2
  exact ⟨i1, i2, S, pdu, cid, C, t2stc, m1, m2⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  encPredK k _ m tr :=
    (∀ ncc flag T, m = ⟪pub "ho_cmd", ncc, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", T⟫⟫ →
      sranFwdHoCmd tr.erase k ncc flag T) ∧
    (m = pub "handover_confirm" →
      ∃ S T j, ActionAt tr.erase j
        (LAction.user (Action.Running S T ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", k⟫⟫))) ∧
    (m = pub "registration_complete" →
      ∃ S C j, ActionAt tr.erase j
        (LAction.user (Action.Running S C ⟪pub "CN", pub "UE", ⟪pub "K_AMF", k⟫⟫))) ∧
    (∀ g, m = ⟪pub "MRU", g⟫ → ∃ j, ActionAt tr.erase j (LAction.user (Action.GUTI_SND g)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := kdfLabelN2 args

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    refine ⟨fun ncc flag T hm => sranFwdHoCmd_later (Trace.erase.mono _ _ hle) (h.1 ncc flag T hm),
      fun hm => ?_, fun hm => ?_, fun g hm => ?_⟩
    · obtain ⟨S, T, j, hj⟩ := h.2.1 hm
      exact ⟨S, T, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
    · obtain ⟨S, C, j, hj⟩ := h.2.2.1 hm
      exact ⟨S, C, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
    · obtain ⟨j, hj⟩ := h.2.2.2 g hm
      exact ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def skHnOk (sk : Bytes) (tr : ProofTrace) : Prop :=
  isFresh sk = true ∧ sk.Invariant tr ∧ sk.label tr = skHnLabel sk

def supiOk (S : Bytes) (tr : ProofTrace) : Prop :=
  isFresh S = true ∧ S.Invariant tr ∧ S.label tr = supiLabel S

def seafOk (S K : Bytes) (tr : ProofTrace) : Prop :=
  isFresh K = true ∧ K.Invariant tr ∧ K.label tr = seafLabel S K

theorem skHnOk_later {sk : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : skHnOk sk tr1) :
    skHnOk sk tr2 :=
  ⟨h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    by rw [← Bytes.label.mono sk tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.2.1)]; exact h.2.2⟩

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
  ∀ x rest, m = ⟪pub "ho_req", x, rest⟫ → x.Invariant tr

/-- A message in a secure channel between `A` and `B`: publishable once both endpoints record
    `Rev(_, "secureChannel")` (which `secureChannel_compromised_out` logs). -/
def chanInv (cid A B m : Bytes) (tr : ProofTrace) : Prop :=
  cid.Publishable tr ∧ m.Invariant tr ∧ pubParts m tr ∧
    ∀ tr', tr ≤ tr' → scRev tr'.erase A → scRev tr'.erase B → m.Publishable tr'

/-- UE handover state invariant after receiving `ho_cmd` (`St_2_UE`..`St_4b_UE`). -/
def ueHo (S guti K0 K Kamf Ks T C H : Bytes) (tr : ProofTrace) : Prop :=
  supiOk S tr ∧ seafOk S K tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧
  T.Invariant tr ∧ isFresh T = true ∧ C.Publishable tr ∧ H.Publishable tr ∧
  ((Kamf = KDF K S ∧ Ks = KDF (KDF Kamf (KDF Kamf (KDF Kamf MAX))) T) ∨
   (Kamf = KDF (KDF K S) K01 ∧ Ks = KDF (KDF Kamf MAX) T)) ∧
  (∃ j, ActionAt tr.erase j (LAction.user (Action.Running S T ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", Ks⟫⟫))) ∧
  (∃ j, ActionAt tr.erase j (LAction.user (Action.Running S C ⟪pub "CN", pub "UE", ⟪pub "K_AMF", Kamf⟫⟫)))

theorem ueHo_later {S guti K0 K Kamf Ks T C H : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : ueHo S guti K0 K Kamf Ks T C H tr1) : ueHo S guti K0 K Kamf Ks T C H tr2 := by
  obtain ⟨hs, hk, hk0, hg, hT, hfT, hC, hH, hkeys, ⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := h
  exact ⟨supiOk_later hle hs, seafOk_later hle hk, Bytes.Invariant.mono_fast _ _ _ hle hk0,
    Bytes.Publishable.mono_fast _ _ _ hle hg, Bytes.Invariant.mono_fast _ _ _ hle hT, hfT,
    Bytes.Publishable.mono_fast _ _ _ hle hC, Bytes.Publishable.mono_fast _ _ _ hle hH, hkeys,
    ⟨j1, actionAt_later (Trace.erase.mono _ _ hle) hj1⟩,
    ⟨j2, actionAt_later (Trace.erase.mono _ _ hle) hj2⟩⟩

/-- CN handover state invariant after forwarding `ho_req` (`St_2_CN`..`St_9_CN`). -/
def cnHo (C K Kamf Ks SRAN TRAN pduS pduT H : Bytes) (tr : ProofTrace) : Prop :=
  ∃ S, supiOk S tr ∧ seafOk S K tr ∧ C.Publishable tr ∧ SRAN.Publishable tr ∧
    TRAN.Publishable tr ∧ isFresh TRAN = true ∧ pduS.Publishable tr ∧ pduT.Publishable tr ∧
    H.Publishable tr ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.CreatePDUSession pduS ⟪C, S, SRAN⟫))) ∧
    ((Kamf = KDF K S ∧ Ks = KDF (KDF Kamf (KDF Kamf (KDF Kamf MAX))) TRAN) ∨
     (Kamf = KDF (KDF K S) K01 ∧ Ks = KDF (KDF Kamf MAX) TRAN)) ∧
    (∃ k, ActionAt tr.erase k (LAction.user (Action.KeyDerived ⟪pub "K_AMF", Kamf⟫ K (KDF K S) S)))

theorem cnHo_later {C K Kamf Ks SRAN TRAN pduS pduT H : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr1) : cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr2 := by
  obtain ⟨S, hs, hk, hC, hS, hT, hfT, hpS, hpT, hH, ⟨j, hj⟩, hkeys, ⟨k, hkd⟩⟩ := h
  exact ⟨S, supiOk_later hle hs, seafOk_later hle hk,
    Bytes.Publishable.mono_fast _ _ _ hle hC, Bytes.Publishable.mono_fast _ _ _ hle hS,
    Bytes.Publishable.mono_fast _ _ _ hle hT, hfT,
    Bytes.Publishable.mono_fast _ _ _ hle hpS, Bytes.Publishable.mono_fast _ _ _ hle hpT,
    Bytes.Publishable.mono_fast _ _ _ hle hH,
    ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩, hkeys,
    ⟨k, actionAt_later (Trace.erase.mono _ _ hle) hkd⟩⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS cid A B m => chanInv cid A B m tr
    | .Sec cid A B m => chanInv cid A B m tr
    | .RcvS cid A B m => chanInv cid A B m tr
    | .CN x => x.Publishable tr
    | .HSS H sk => H.Publishable tr ∧ skHnOk sk tr ∧ ∃ p, sk = freshAt p ∧ H = freshAt (p + 1)
    | .Pk H pkH => ∃ sk p, pkH = pk(sk) ∧ skHnOk sk tr ∧ sk = freshAt p ∧ H = freshAt (p + 1)
    | .NG_RAN x => x.Publishable tr ∧ isFresh x = true
    | .UE S P C => supiOk S tr ∧ P.Publishable tr ∧ C.Publishable tr
    | .Ltk_sym S _ d => supiOk S tr ∧ ∃ K, d = ⟪pub "K_SEAF", K⟫ ∧ seafOk S K tr
    | .Session_key S _ d =>
        (∃ K, d = ⟪pub "K_AMF", KDF K S⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K, d = ⟪pub "K_AMF", KDF (KDF K S) K01⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K, d = ⟪pub "K_gNB", KDF (KDF K S) MAX⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K T, d = ⟪pub "K_gNB", KDF (KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))) T⟫ ∧
          supiOk S tr ∧ seafOk S K tr ∧ isFresh T = true ∧ T.Invariant tr) ∨
        (∃ K T, d = ⟪pub "K_gNB", KDF (KDF (KDF (KDF K S) K01) MAX) T⟫ ∧
          supiOk S tr ∧ seafOk S K tr ∧ isFresh T = true ∧ T.Invariant tr)
    | .Intermediate_key S _ _ d =>
        (∃ K, d = ⟪pub "NH", KDF (KDF K S) (KDF (KDF K S) MAX)⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K, d = ⟪pub "NH", KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K, d = ⟪pub "NH", KDF (KDF (KDF K S) K01) MAX⟫ ∧ supiOk S tr ∧ seafOk S K tr) ∨
        (∃ K, d = ⟪pub "NH", KDF (KDF (KDF K S) K01) (KDF (KDF (KDF K S) K01) MAX)⟫ ∧ supiOk S tr ∧ seafOk S K tr)
    | .PDU_Session p C S R =>
        p.Publishable tr ∧ C.Publishable tr ∧ supiOk S tr ∧ R.Publishable tr ∧
        ∃ j, ActionAt tr.erase j (LAction.user (Action.CreatePDUSession p ⟪C, S, R⟫))
    | .N2 cid R C => cid.Publishable tr ∧ R.Publishable tr ∧ C.Publishable tr
    | .St_1_SRAN S Kg p T => S.Publishable tr ∧ Kg.Invariant tr ∧ p.Publishable tr ∧ T.Publishable tr
    | .St_2_SRAN S Kg T p => S.Publishable tr ∧ Kg.Invariant tr ∧ T.Publishable tr ∧ p.Publishable tr
    | .St_3_SRAN _ Kg => Kg.Invariant tr
    | .St_1_TRAN _ Ks _ _ => Ks.Invariant tr
    | .St_2_TRAN _ Ks _ => Ks.Invariant tr
    | .St_3_TRAN _ Ks _ => Ks.Invariant tr
    | .St_4_TRAN _ _ => True
    | .St_1_UE S guti K0 K Kamf Kg NH _ _ C H =>
        supiOk S tr ∧ seafOk S K tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧
        C.Publishable tr ∧ H.Publishable tr ∧ Kamf = KDF K S ∧ Kg = KDF Kamf MAX ∧ NH = Kg ∧
        ∃ k, ActionAt tr.erase k (LAction.user (Action.KeyDerived ⟪pub "K_AMF", Kamf⟫ K Kamf S))
    | .St_2_UE S guti K0 K Kamf Ks _ _ T C H => ueHo S guti K0 K Kamf Ks T C H tr
    | .St_3_UE S guti K0 K Kamf Ks _ _ T C H => ueHo S guti K0 K Kamf Ks T C H tr
    | .St_4_UE S guti K0 K Kamf Ks _ _ T C H => ueHo S guti K0 K Kamf Ks T C H tr
    | .St_4a_UE S guti K0 K Kamf Ks _ _ T C H => ueHo S guti K0 K Kamf Ks T C H tr
    | .St_4b_UE S guti K0 K Kamf Ks _ _ T C H => ueHo S guti K0 K Kamf Ks T C H tr
    | .St_5_UE S guti K0 _ C H =>
        supiOk S tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧ C.Publishable tr ∧ H.Publishable tr
    | .St_1_CN C K Kamf SRAN TRAN pdu NH _ H =>
        ∃ S, supiOk S tr ∧ seafOk S K tr ∧ C.Publishable tr ∧ SRAN.Publishable tr ∧
          TRAN.Publishable tr ∧ isFresh TRAN = true ∧ pdu.Publishable tr ∧ H.Publishable tr ∧
          Kamf = KDF K S ∧ NH = KDF Kamf (KDF Kamf MAX) ∧
          (∃ j, ActionAt tr.erase j (LAction.user (Action.CreatePDUSession pdu ⟪C, S, SRAN⟫))) ∧
          (∃ k, ActionAt tr.erase k (LAction.user (Action.KeyDerived ⟪pub "K_AMF", Kamf⟫ K Kamf S)))
    | .St_2_CN C K Kamf Ks SRAN TRAN _ pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_3_CN C K Kamf Ks SRAN TRAN _ _ pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_4_CN C K Kamf Ks SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_5_CN C K Kamf Ks SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_6_CN C K Kamf Ks SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_6a_CN C K Kamf Ks _ SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_6b_CN C K Kamf Ks _ SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_7_CN C K Kamf Ks _ SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_8_CN C K Kamf Ks _ SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_9_CN C K Kamf Ks _ SRAN TRAN pduS pduT _ _ H => cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr
    | .St_10_CN C _ _ _ pduT H => C.Publishable tr ∧ pduT.Publishable tr ∧ H.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have hp : ∀ {x : Bytes}, x.Publishable tr1 → x.Publishable tr2 := fun h => Bytes.Publishable.mono_fast _ _ _ hle h
    have hi : ∀ {x : Bytes}, x.Invariant tr1 → x.Invariant tr2 := fun h => Bytes.Invariant.mono_fast _ _ _ hle h
    have hch : ∀ {cid A B m : Bytes}, chanInv cid A B m tr1 → chanInv cid A B m tr2 := by
      intro cid A B m ⟨hc, hm, hparts, hr⟩
      exact ⟨hp hc, hi hm, fun x rest he => hi (hparts x rest he),
        fun tr' h2 hsA hsB => hr tr' (Trace.le_trans _ _ _ hle h2) hsA hsB⟩
    cases f with
    | SndS cid A B m => exact hch h
    | Sec cid A B m => exact hch h
    | RcvS cid A B m => exact hch h
    | CN x => exact hp h
    | HSS H sk => exact ⟨hp h.1, skHnOk_later hle h.2.1, h.2.2⟩
    | Pk H pkH => obtain ⟨sk, p, hpk, hsk, hp1, hp2⟩ := h; exact ⟨sk, p, hpk, skHnOk_later hle hsk, hp1, hp2⟩
    | NG_RAN x => exact ⟨hp h.1, h.2⟩
    | UE S P C => exact ⟨supiOk_later hle h.1, hp h.2.1, hp h.2.2⟩
    | Ltk_sym S C d => obtain ⟨hs, K, hd, hk⟩ := h; exact ⟨supiOk_later hle hs, K, hd, seafOk_later hle hk⟩
    | Session_key S X d =>
      rcases h with ⟨K, hd, hs, hk⟩ | ⟨K, hd, hs, hk⟩ | ⟨K, hd, hs, hk⟩ |
        ⟨K, T, hd, hs, hk, hf, hT⟩ | ⟨K, T, hd, hs, hk, hf, hT⟩
      · exact .inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩
      · exact .inr (.inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩)
      · exact .inr (.inr (.inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩))
      · exact .inr (.inr (.inr (.inl ⟨K, T, hd, supiOk_later hle hs, seafOk_later hle hk, hf, hi hT⟩)))
      · exact .inr (.inr (.inr (.inr ⟨K, T, hd, supiOk_later hle hs, seafOk_later hle hk, hf, hi hT⟩)))
    | Intermediate_key S R C d =>
      rcases h with ⟨K, hd, hs, hk⟩ | ⟨K, hd, hs, hk⟩ | ⟨K, hd, hs, hk⟩ | ⟨K, hd, hs, hk⟩
      · exact .inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩
      · exact .inr (.inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩)
      · exact .inr (.inr (.inl ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩))
      · exact .inr (.inr (.inr ⟨K, hd, supiOk_later hle hs, seafOk_later hle hk⟩))
    | PDU_Session p C S R =>
      obtain ⟨h1, h2, h3, h4, j, hj⟩ := h
      exact ⟨hp h1, hp h2, supiOk_later hle h3, hp h4, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
    | N2 cid R C => exact ⟨hp h.1, hp h.2.1, hp h.2.2⟩
    | St_1_SRAN S Kg p T => exact ⟨hp h.1, hi h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_2_SRAN S Kg T p => exact ⟨hp h.1, hi h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_3_SRAN S Kg => exact hi h
    | St_1_TRAN T Ks S p => exact hi h
    | St_2_TRAN T Ks S => exact hi h
    | St_3_TRAN T Ks S => exact hi h
    | St_4_TRAN T S => trivial
    | St_1_UE S guti K0 K Kamf Kg NH ncc R C H =>
      obtain ⟨hs, hk, hk0, hg, hC, hH, h1, h2, h3, k, hkd⟩ := h
      exact ⟨supiOk_later hle hs, seafOk_later hle hk, hi hk0, hp hg, hp hC, hp hH, h1, h2, h3,
        k, actionAt_later (Trace.erase.mono _ _ hle) hkd⟩
    | St_2_UE _ _ _ _ _ _ _ _ _ _ _ => exact ueHo_later hle h
    | St_3_UE _ _ _ _ _ _ _ _ _ _ _ => exact ueHo_later hle h
    | St_4_UE _ _ _ _ _ _ _ _ _ _ _ => exact ueHo_later hle h
    | St_4a_UE _ _ _ _ _ _ _ _ _ _ _ => exact ueHo_later hle h
    | St_4b_UE _ _ _ _ _ _ _ _ _ _ _ => exact ueHo_later hle h
    | St_5_UE S guti K0 T C H => exact ⟨supiOk_later hle h.1, hi h.2.1, hp h.2.2.1, hp h.2.2.2.1, hp h.2.2.2.2⟩
    | St_1_CN C K Kamf SRAN TRAN pdu NH ncc H =>
      obtain ⟨S, hs, hk, hC, hS, hT, hfT, hpdu, hH, h1, h2, ⟨j, hj⟩, ⟨k, hkd⟩⟩ := h
      exact ⟨S, supiOk_later hle hs, seafOk_later hle hk, hp hC, hp hS, hp hT, hfT, hp hpdu, hp hH,
        h1, h2, ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩,
        ⟨k, actionAt_later (Trace.erase.mono _ _ hle) hkd⟩⟩
    | St_2_CN _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_3_CN _ _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_4_CN _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_5_CN _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_6_CN _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_6a_CN _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_6b_CN _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_7_CN _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_8_CN _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_9_CN _ _ _ _ _ _ _ _ _ _ _ _ => exact cnHo_later hle h
    | St_10_CN C Ka S T p H => exact ⟨hp h.1, hp h.2.1, hp h.2.2⟩

/-- What a `Rev(X, d)` reveals. -/
def revInv (d : Bytes) (acts : List (LAction Action)) : Prop :=
  (∀ x, d = ⟪pub "SK_HN", x⟫ → isFresh x = true) ∧
  (∀ x, d = ⟪pub "SUPI", x⟫ → isFresh x = true) ∧
  (∀ x, d = ⟪pub "K_SEAF", x⟫ → isFresh x = true) ∧
  (∀ x, d = ⟪pub "K_AMF", x⟫ → ∃ S K, isFresh K = true ∧ isFresh S = true ∧
    (x = KDF K S ∨ x = KDF (KDF K S) K01) ∧
    LAction.user (Action.Rev S ⟪pub "K_AMF", x⟫) ∈ acts) ∧
  (∀ x, d = ⟪pub "K_gNB", x⟫ → ∃ S K, isFresh K = true ∧ isFresh S = true ∧
    (x = KDF (KDF K S) MAX ∨
     (∃ T, isFresh T = true ∧ x = KDF (KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))) T) ∨
     (∃ T, isFresh T = true ∧ x = KDF (KDF (KDF (KDF K S) K01) MAX) T)) ∧
    LAction.user (Action.Rev S ⟪pub "K_gNB", x⟫) ∈ acts) ∧
  (∀ x, d = ⟪pub "NH", x⟫ → ∃ S K, isFresh K = true ∧ isFresh S = true ∧
    (x = KDF (KDF K S) (KDF (KDF K S) MAX) ∨
     x = KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX)) ∨
     x = KDF (KDF (KDF K S) K01) MAX ∨
     x = KDF (KDF (KDF K S) K01) (KDF (KDF (KDF K S) K01) MAX)) ∧
    LAction.user (Action.Rev S ⟪pub "NH", x⟫) ∈ acts) ∧
  (∀ t x, d = ⟪t, x⟫ →
    t = pub "SK_HN" ∨ t = pub "SUPI" ∨ t = pub "K_SEAF" ∨ t = pub "K_AMF" ∨ t = pub "K_gNB" ∨ t = pub "NH")

/-- What `KeyDerived(d, p, r, s)` and `Bind(d, t)` record. -/
def kdInv (d p r s : Bytes) (acts : List (LAction Action)) : Prop :=
  (∀ q, d = ⟪pub "K_AMF", q⟫ → (q = KDF p s ∧ r = q) ∨ (r = KDF p s ∧ q = KDF r K01)) ∧
  (∀ x, d = ⟪pub "K_gNB", x⟫ → r = KDF p s ∧ x = KDF r MAX) ∧
  (∀ x, d = ⟪pub "K_gNB_star", x⟫ →
    ∀ t, LAction.user (Action.Bind ⟪pub "K_gNB_star", x⟫ t) ∈ acts →
      ∃ T, isFresh T = true ∧ x = KDF t T ∧
        ((r = KDF p s ∧ t = KDF r (KDF r (KDF r MAX))) ∨
         (r = KDF (KDF p s) K01 ∧ t = KDF r MAX)))

/-- What `Secret(d)` records with its honest parties. -/
def secInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ s, d = ⟪pub "SUPI", s⟫ → supiOk s tr ∧ LAction.user (Action.Honest s) ∈ acts) ∧
  (∀ p, d = ⟪pub "K_SEAF", p⟫ → ∃ S, seafOk S p tr ∧ LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ q, d = ⟪pub "K_AMF", q⟫ → ∃ S K,
    (q = KDF K S ∨ q = KDF (KDF K S) K01) ∧ supiOk S tr ∧ seafOk S K tr ∧
    LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ r, d = ⟪pub "K_gNB", r⟫ → ∃ S K k, r = KDF (KDF K S) MAX ∧ supiOk S tr ∧ seafOk S K tr ∧
    ActionAt tr.erase k (LAction.user (Action.KeyDerived ⟪pub "K_AMF", KDF K S⟫ K (KDF K S) S)) ∧
    LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ r, d = ⟪pub "K_gNB_star", r⟫ → ∃ S K C T q k, supiOk S tr ∧ seafOk S K tr ∧
    isFresh T = true ∧
    ((q = KDF K S ∧ r = KDF (KDF q (KDF q (KDF q MAX))) T) ∨
     (q = KDF (KDF K S) K01 ∧ r = KDF (KDF q MAX) T)) ∧
    ActionAt tr.erase k (LAction.user (Action.KeyDerived ⟪pub "K_AMF", q⟫ K (KDF K S) S)) ∧
    ueCnAct tr.erase S C ∧
    LAction.user (Action.Honest S) ∈ acts ∧ LAction.user (Action.Honest C) ∈ acts)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev _ d => revInv d acts
    | .KeyDerived d p r s => kdInv d p r s acts
    | .Secret d => secInv d acts tr
    | .GUTI_SND g => g.Publishable tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Term and label helpers -/

theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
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

theorem fresh_ne_pub {x : Bytes} {s : String} (h : isFresh x = true) : x ≠ pub s := by
  intro e; rw [e, pub_not_fresh] at h; exact Bool.false_ne_true h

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

theorem tuple_inv {xs : List Bytes} {tr : ProofTrace} (h : xs ≠ [])
    (hm : ∀ x ∈ xs, x.Invariant tr) : (tuple sig xs).Invariant tr :=
  tuple_Invariant sig_known rfl h hm

theorem tuple_args_inv {xs : List Bytes} {tr : ProofTrace} (h : (tuple sig xs).Invariant tr) :
    ∀ x ∈ xs, x.Invariant tr :=
  tuple_args_Invariant sig_known rfl h

theorem kdf_rev_pub {args : List Bytes} {tr : ProofTrace} (hi : (app sig "KDF" args).Invariant tr)
    (h : ∃ j X t, ActionAt tr.erase j (LAction.user (Action.Rev X ⟪t, app sig "KDF" args⟫))) :
    (app sig "KDF" args).Publishable tr := by
  refine ⟨hi, ?_⟩
  rw [ek args, node_label_kdf kdf_role (by decide)]
  intro T hT _
  obtain ⟨j, X, t, hj⟩ := h
  simp only [Label.isCorrupt_join]
  exact .inl (.inl ⟨j, X, t, actionAt_later hT hj⟩)

theorem kgnb1_sc_pub {K S C : Bytes} {tr : ProofTrace}
    (hK : K.Invariant tr) (hS : S.Invariant tr)
    (hu : ueCnAct tr.erase S C) (hsc : scRev tr.erase C) :
    (KDF (KDF (KDF K S) K01) MAX).Publishable tr := by
  refine ⟨kdf_Inv (kdf_Inv (kdf_Inv hK hS) (pub_publishable _ _).1) (pub_publishable _ _).1, ?_⟩
  rw [show KDF (KDF (KDF K S) K01) MAX = app sig "KDF" [KDF (KDF K S) K01, MAX] from rfl,
    ek, node_label_kdf kdf_role (by decide)]
  intro T hT _
  simp only [Label.isCorrupt_join]
  exact .inl (.inr (.inl ⟨K, S, C, rfl, ueCnAct_later hT hu, scRev_later hT hsc⟩))

theorem nh1_sc_pub {K S C : Bytes} {tr : ProofTrace}
    (hK : K.Invariant tr) (hS : S.Invariant tr)
    (hu : ueCnAct tr.erase S C) (hsc : scRev tr.erase C) :
    (KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))).Publishable tr := by
  have hamf := kdf_Inv hK hS
  have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr).1
  refine ⟨kdf_Inv hamf (kdf_Inv hamf hkg), ?_⟩
  rw [show KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX)) =
      app sig "KDF" [KDF K S, KDF (KDF K S) (KDF (KDF K S) MAX)] from rfl,
    ek, node_label_kdf kdf_role (by decide)]
  intro T hT _
  simp only [Label.isCorrupt_join]
  exact .inl (.inr (.inr ⟨K, S, C, rfl, ueCnAct_later hT hu, scRev_later hT hsc⟩))

theorem chan_pub {cid A B m : Bytes} {tr : ProofTrace} (hc : cid.Publishable tr) (hm : m.Publishable tr) :
    chanInv cid A B m tr := by
  refine ⟨hc, hm.1, fun x rest he => ?_, fun tr' hle _ _ => lpub hle hm⟩
  subst he
  exact (tuple_args_publishable sig_known rfl hm (by simp) x (by simp)).1

theorem revInv_sc {acts : List (LAction Action)} : revInv (pub "secureChannel") acts :=
  ⟨fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ h => (pair_ne_pub h.symm).elim, fun _ h => (pair_ne_pub h.symm).elim,
   fun _ _ h => (pair_ne_pub h.symm).elim⟩

theorem senc_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Invariant tr)
    (hp : AppPreds.encPredK k (k.usage tr) m tr) : senc(m, k).Publishable tr := by
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, hp⟩)

theorem senc_msg_inv {m k : Bytes} {tr : ProofTrace} (h : senc(m, k).Publishable tr) :
    m.Invariant tr := by
  rw [esenc] at h
  exact (senc_inv h).1

theorem pdu_eq_supi {tr : ExecTrace} (hpdu : pduUnique tr) {p C S1 S2 R : Bytes} {j1 j2 : Nat}
    (h1 : ActionAt tr j1 (LAction.user (Action.CreatePDUSession p ⟪C, S1, R⟫)))
    (h2 : ActionAt tr j2 (LAction.user (Action.CreatePDUSession p ⟪C, S2, R⟫))) : S1 = S2 := by
  have he := hpdu p _ _ j1 j2 h1 h2
  have hinj := tuple_inj sig_known rfl (by simp) he
  simp only [List.cons.injEq, and_true] at hinj
  exact hinj.2

theorem ueHo_kamf_Inv {S guti K0 K Kamf Ks T C H : Bytes} {tr : ProofTrace}
    (h : ueHo S guti K0 K Kamf Ks T C H tr) : Kamf.Invariant tr := by
  obtain ⟨hs, hk, -, -, -, -, -, -, hkeys, -, -⟩ := h
  have hamf := kdf_Inv hk.2.1 hs.2.1
  rcases hkeys with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hamf
  · exact kdf_Inv hamf (pub_publishable _ _).1

theorem ueHo_ks_Inv {S guti K0 K Kamf Ks T C H : Bytes} {tr : ProofTrace}
    (h : ueHo S guti K0 K Kamf Ks T C H tr) : Ks.Invariant tr := by
  obtain ⟨hs, hk, -, -, hT, -, -, -, hkeys, -, -⟩ := h
  have hamf := kdf_Inv hk.2.1 hs.2.1
  rcases hkeys with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr).1
    exact kdf_Inv (kdf_Inv hamf (kdf_Inv hamf hkg)) hT
  · exact kdf_Inv (kdf_Inv (kdf_Inv hamf (pub_publishable "0x01" tr).1) (pub_publishable "MAX_NAS_COUNT" tr).1) hT

theorem cnHo_kamf_Inv {C K Kamf Ks SRAN TRAN pduS pduT H : Bytes} {tr : ProofTrace}
    (h : cnHo C K Kamf Ks SRAN TRAN pduS pduT H tr) : Kamf.Invariant tr := by
  obtain ⟨S, hs, hk, -, -, -, -, -, -, -, -, hkeys, -⟩ := h
  have hamf := kdf_Inv hk.2.1 hs.2.1
  rcases hkeys with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hamf
  · exact kdf_Inv hamf (pub_publishable _ _).1

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

/-! ## The 45 rules keep the invariant -/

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
    rcases ha with rfl | rfl | rfl
    · exact revInv_sc
    · exact revInv_sc
    · trivial
  · intro c hc
    simp only [secureChannel_compromised_in, List.mem_singleton] at hc; subst hc
    exact chan_pub (lpub hle (hp _ (by simp))) (lpub hle (hp _ (by simp)))⟩

theorem cout_ok : RuleInvF secureChannel_compromised_out (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hc, -, -, hrev⟩ := (h1 : chanInv σ.cid σ.A σ.B σ.m tr)
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact revInv_sc
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho; subst ho
    have hscA : scRev tr'.erase σ.A := ⟨tr.length, _, hlog, by simp [mkInstance, secureChannel_compromised_out]⟩
    have hscB : scRev tr'.erase σ.B := ⟨tr.length, _, hlog, by simp [mkInstance, secureChannel_compromised_out]⟩
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨lpub hle hc, hrev tr' hle hscA hscB⟩)⟩

theorem initCN_ok : RuleInvF init_CN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, init_CN, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := fresh_pub (lift3 hle (hfr 0 (by decide)))
  refine ⟨fun c hc => ?_, fun o ho => ?_⟩
  · simp only [init_CN, List.mem_singleton] at hc; subst hc; exact h0
  · simp only [init_CN, List.mem_singleton] at ho; subst ho; exact h0⟩

def hnL (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => skHnLabel v, Usage.nothing) else noL

theorem initHN_ok : RuleInvF init_HN (fun _ i => hnL i) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = skHnLabel fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have h1 : fr[1].Invariant tr ∧ fr[1].label tr = Label.pub ∧ fr[1].HasUsage Usage.nothing tr :=
    hfr 1 (by decide)
  have hp0 := hpos 0 (by decide)
  have hp1 := hpos 1 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_HN, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hsk : skHnOk fr[0] tr' := ⟨hp0.1, linv hle h0.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
  have hH := fresh_pub (lift3 hle h1)
  have he0 : fr[0] = freshAt (tr.length - 2) := by simpa [init_HN] using hp0.2
  have he1 : fr[1] = freshAt (tr.length - 2 + 1) := by simpa [init_HN] using hp1.2
  refine ⟨fun c hc => ?_, fun o ho => ?_⟩
  · simp only [init_HN, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hH, hsk, tr.length - 2, he0, he1⟩
    · exact ⟨fr[0], tr.length - 2, rfl, hsk, he0, he1⟩
  · simp only [init_HN, List.mem_singleton] at ho; subst ho
    refine tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hH, by rw [epk]; exact pk_publishable hsk.2.1⟩)⟩

theorem initRAN_ok : RuleInvF init_RAN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  refine ⟨by simp [eventInv_mkInstance, init_RAN, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0' := fresh_pub (lift3 hle h0)
  refine ⟨fun c hc => ?_, fun o ho => ?_⟩
  · simp only [init_RAN, List.mem_singleton] at hc; subst hc; exact ⟨h0', hf0⟩
  · simp only [init_RAN, List.mem_singleton] at ho; subst ho; exact h0'⟩

def createUeL (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => supiLabel v, Usage.nothing) else noL

theorem createUE_ok : RuleInvF create_UE (fun _ i => createUeL i) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.CN σ.CN_ID))) (by simp [create_UE])
  simp only [Prem.fact, stateInv_user] at h1
  have hcn : σ.CN_ID.Publishable tr := h1
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = supiLabel fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have h1' : fr[1].Invariant tr ∧ fr[1].label tr = Label.pub ∧ fr[1].HasUsage Usage.nothing tr :=
    hfr 1 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  refine ⟨by simp [eventInv_mkInstance, create_UE, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [create_UE]⟩⟩
  have hs0 : supiOk fr[0] tr' := ⟨hf0, linv hle h0.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
  intro c hc
  simp only [create_UE, List.mem_singleton] at hc; subst hc
  exact ⟨hs0, fresh_pub (lift3 hle h1'), lpub hle hcn⟩⟩

def ueL (S : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => seafLabel S v, Usage.nothing) else noL

theorem initUE_ok : RuleInvF init_UE (fun σ i => ueL σ.SUPI i) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.UE σ.SUPI σ.PEI σ.CN_ID))) (by simp [init_UE])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.HN_ID σ.sk_HN))) (by simp [init_UE])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.SRAN_ID))) (by simp [init_UE])
  have h5 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.TRAN_ID))) (by simp [init_UE])
  simp only [Prem.fact, stateInv_user] at h1 h3 h4 h5
  obtain ⟨hs1, -, hcn⟩ := (h1 : supiOk σ.SUPI tr ∧ _ ∧ _)
  obtain ⟨hH, -, -⟩ := (h3 : σ.HN_ID.Publishable tr ∧ _ ∧ _)
  obtain ⟨hSR, -⟩ := (h4 : σ.SRAN_ID.Publishable tr ∧ _)
  obtain ⟨hTR, hfTR⟩ := (h5 : σ.TRAN_ID.Publishable tr ∧ _)
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = seafLabel σ.SUPI fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  have h1' : fr[1].Invariant tr ∧ fr[1].label tr = Label.pub ∧ fr[1].HasUsage Usage.nothing tr := hfr 1 (by decide)
  have h2' : fr[2].Invariant tr ∧ fr[2].label tr = Label.pub ∧ fr[2].HasUsage Usage.nothing tr := hfr 2 (by decide)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [init_UE]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun q hq => ?_, fun _ hq => absurd (pair_inj' hq).1 (pub_ne (by decide)),
        fun _ hq => absurd (pair_inj' hq).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hq; exact .inl ⟨rfl, rfl⟩
    · refine ⟨fun _ hq => absurd (pair_inj' hq).1 (pub_ne (by decide)), fun x hx => ?_,
        fun _ hq => absurd (pair_inj' hq).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨rfl, rfl⟩
  · have hs' := supiOk_later hle hs1
    have hk : seafOk σ.SUPI fr[0] tr' := ⟨hf0, linv hle h0.1,
      by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
    have hg := fresh_pub (lift3 hle h1')
    have hp := fresh_pub (lift3 hle h2')
    have hamf := kdf_Inv hk.2.1 hs'.2.1
    have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
    have hpdu : ActionAt tr'.erase tr.length
        (LAction.user (Action.CreatePDUSession fr[2] ⟪σ.CN_ID, σ.SUPI, σ.SRAN_ID⟫)) :=
      ⟨_, hlog, by simp [mkInstance, init_UE, init_UE.PDU_SESSION_ID]; rfl⟩
    have hkd : ActionAt tr'.erase tr.length
        (LAction.user (Action.KeyDerived ⟪pub "K_AMF", KDF fr[0] σ.SUPI⟫ fr[0] (KDF fr[0] σ.SUPI) σ.SUPI)) :=
      ⟨_, hlog, by simp [mkInstance, init_UE, init_UE.K_AMF, init_UE.K_SEAF]; exact .inl ⟨rfl, rfl, rfl⟩⟩
    intro c hc'
    simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hs', fr[0], rfl, hk⟩
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact .inr (.inr (.inl ⟨fr[0], rfl, hs', hk⟩))
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact ⟨hp, lpub hle hcn, hs', lpub hle hSR, tr.length, hpdu⟩
    · exact ⟨lpub hle hSR, hkg, hp, lpub hle hTR⟩
    · exact ⟨hs', hk, hk.2.1, hg, lpub hle hcn, lpub hle hH, rfl, rfl, rfl, tr.length, hkd⟩
    · exact ⟨σ.SUPI, hs', hk, lpub hle hcn, lpub hle hSR, lpub hle hTR, hfTR, hp, lpub hle hH,
        rfl, rfl, ⟨tr.length, hpdu⟩, ⟨tr.length, hkd⟩⟩⟩

theorem connN2_ok : RuleInvF connect_networks_N2 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.RAN_ID))) (by simp [connect_networks_N2])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.CN σ.CN_ID))) (by simp [connect_networks_N2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have hR : σ.RAN_ID.Publishable tr := (h1 : σ.RAN_ID.Publishable tr ∧ _).1
  have hC : σ.CN_ID.Publishable tr := h2
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, connect_networks_N2, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [connect_networks_N2]⟩⟩
  intro c hc
  simp only [connect_networks_N2, List.mem_singleton] at hc; subst hc
  exact ⟨lpub hle h0, lpub hle hR, lpub hle hC⟩⟩

theorem revSkHn_ok : RuleInvF reveal_sk_HN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.HN_ID σ.sk_HN))) (by simp [reveal_sk_HN])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, hsk, -⟩ := (h1 : _ ∧ skHnOk σ.sk_HN tr ∧ _)
  have hrev : revInv ⟪pub "SK_HN", σ.sk_HN⟫
      (mkInstance reveal_sk_HN.name (reveal_sk_HN.actions σ fr) (reveal_sk_HN.prems σ fr) hs).actions :=
    ⟨fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact hsk.1,
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ _ hx => .inl (pair_inj' hx).1.symm⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_sk_HN], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha; simp only [reveal_sk_HN, List.mem_singleton] at ha; subst ha; exact hrev
  · intro o ho; simp only [reveal_sk_HN, List.mem_singleton] at ho; subst ho
    have hsk' := skHnOk_later hle hsk
    refine ⟨hsk'.2.1, ?_⟩
    rw [hsk'.2.2]
    intro T hT _
    exact ⟨tr.length, σ.HN_ID, actionAt_later hT ⟨_, hlog, by simp [mkInstance, reveal_sk_HN]⟩⟩⟩

theorem revSupi_ok : RuleInvF reveal_supi (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym σ.SUPI σ.CN_ID ⟪pub "K_SEAF", σ.K_SEAF⟫)))
    (by simp [reveal_supi])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hs1, -⟩ := (h1 : supiOk σ.SUPI tr ∧ _)
  have hrev : revInv ⟪pub "SUPI", σ.SUPI⟫
      (mkInstance reveal_supi.name (reveal_supi.actions σ fr) (reveal_supi.prems σ fr) hs).actions :=
    ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact hs1.1,
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ _ hx => .inr (.inl (pair_inj' hx).1.symm)⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_supi], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha; simp only [reveal_supi, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hrev
  · intro o ho; simp only [reveal_supi, List.mem_singleton] at ho; subst ho
    have hs' := supiOk_later hle hs1
    refine ⟨hs'.2.1, ?_⟩
    rw [hs'.2.2]
    intro T hT _
    exact .inl ⟨tr.length, actionAt_later hT ⟨_, hlog, by simp [mkInstance, reveal_supi]⟩⟩⟩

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
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact hk.1,
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
     fun _ _ hx => .inr (.inr (.inl (pair_inj' hx).1.symm))⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_ltk_k_seaf], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha; simp only [reveal_ltk_k_seaf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hrev
  · intro o ho; simp only [reveal_ltk_k_seaf, List.mem_singleton] at ho; subst ho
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
  rcases h1 with ⟨K, hd, hs1, hk⟩ | ⟨K, hd, hs1, hk⟩ | ⟨K, hd, -, -⟩ | ⟨K, T, hd, -, -, -, -⟩ | ⟨K, T, hd, -, -, -, -⟩
  · obtain ⟨-, hKamf⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_AMF", σ.K_AMF⟫
        (mkInstance reveal_session_key_k_amf.name (reveal_session_key_k_amf.actions σ fr)
          (reveal_session_key_k_amf.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inl hKamf,
         by simp [mkInstance, reveal_session_key_k_amf]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ _ hx => .inr (.inr (.inr (.inl (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_amf], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_session_key_k_amf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_session_key_k_amf, List.mem_singleton] at ho; subst ho
      rw [hKamf]
      exact kdf_rev_pub (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1))
        ⟨tr.length, σ.SUPI, pub "K_AMF", _, hlog, by simp [mkInstance, reveal_session_key_k_amf, hKamf]⟩
  · obtain ⟨-, hKamf⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_AMF", σ.K_AMF⟫
        (mkInstance reveal_session_key_k_amf.name (reveal_session_key_k_amf.actions σ fr)
          (reveal_session_key_k_amf.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inr hKamf,
         by simp [mkInstance, reveal_session_key_k_amf]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ _ hx => .inr (.inr (.inr (.inl (pair_inj' hx).1.symm)))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_amf], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_session_key_k_amf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_session_key_k_amf, List.mem_singleton] at ho; subst ho
      rw [hKamf]
      exact kdf_rev_pub (kdf_Inv (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)) (pub_publishable _ _).1)
        ⟨tr.length, σ.SUPI, pub "K_AMF", _, hlog, by simp [mkInstance, reveal_session_key_k_amf, hKamf]⟩
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))⟩

theorem revGnb_ok : RuleInvF reveal_session_key_k_gnb (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.RAN_ID ⟪pub "K_gNB", σ.K_gNB⟫)))
    (by simp [reveal_session_key_k_gnb])
  simp only [Prem.fact, stateInv_user] at h1
  rcases h1 with ⟨K, hd, -, -⟩ | ⟨K, hd, -, -⟩ | ⟨K, hd, hs1, hk⟩ |
    ⟨K, T, hd, hs1, hk, hfT, hT⟩ | ⟨K, T, hd, hs1, hk, hfT, hT⟩
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · exact absurd (pair_inj' hd).1 (pub_ne (by decide))
  · obtain ⟨-, hKg⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_gNB", σ.K_gNB⟫
        (mkInstance reveal_session_key_k_gnb.name (reveal_session_key_k_gnb.actions σ fr)
          (reveal_session_key_k_gnb.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inl hKg,
         by simp [mkInstance, reveal_session_key_k_gnb]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ _ hx => .inr (.inr (.inr (.inr (.inl (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_session_key_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho; subst ho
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
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1,
         .inr (.inl ⟨T, hfT, hKg⟩), by simp [mkInstance, reveal_session_key_k_gnb]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ _ hx => .inr (.inr (.inr (.inr (.inl (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_session_key_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho; subst ho
      have hamf := kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)
      have hkg0 := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
      rw [hKg]
      exact kdf_rev_pub (kdf_Inv (kdf_Inv hamf (kdf_Inv hamf hkg0)) (linv hle hT))
        ⟨tr.length, σ.SUPI, pub "K_gNB", _, hlog, by simp [mkInstance, reveal_session_key_k_gnb, hKg]⟩
  · obtain ⟨-, hKg⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "K_gNB", σ.K_gNB⟫
        (mkInstance reveal_session_key_k_gnb.name (reveal_session_key_k_gnb.actions σ fr)
          (reveal_session_key_k_gnb.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1,
         .inr (.inr ⟨T, hfT, hKg⟩), by simp [mkInstance, reveal_session_key_k_gnb]⟩,
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ _ hx => .inr (.inr (.inr (.inr (.inl (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_session_key_k_gnb, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho; subst ho
      have hamf := kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)
      have hamf1 := kdf_Inv hamf (pub_publishable "0x01" tr').1
      rw [hKg]
      exact kdf_rev_pub (kdf_Inv (kdf_Inv hamf1 (pub_publishable _ _).1) (linv hle hT))
        ⟨tr.length, σ.SUPI, pub "K_gNB", _, hlog, by simp [mkInstance, reveal_session_key_k_gnb, hKg]⟩⟩

theorem revNh_ok : RuleInvF reveal_intermediate_key_nh (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Intermediate_key σ.SUPI σ.RAN_ID σ.CN_ID ⟪pub "NH", σ.NH⟫)))
    (by simp [reveal_intermediate_key_nh])
  simp only [Prem.fact, stateInv_user] at h1
  rcases h1 with ⟨K, hd, hs1, hk⟩ | ⟨K, hd, hs1, hk⟩ | ⟨K, hd, hs1, hk⟩ | ⟨K, hd, hs1, hk⟩
  · obtain ⟨-, hNh⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "NH", σ.NH⟫
        (mkInstance reveal_intermediate_key_nh.name (reveal_intermediate_key_nh.actions σ fr)
          (reveal_intermediate_key_nh.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inl hNh,
         by simp [mkInstance, reveal_intermediate_key_nh]⟩,
       fun _ _ hx => .inr (.inr (.inr (.inr (.inr (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_intermediate_key_nh, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho; subst ho
      have hamf := kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)
      rw [hNh]
      exact kdf_rev_pub (kdf_Inv hamf (kdf_Inv hamf (pub_publishable _ _).1))
        ⟨tr.length, σ.SUPI, pub "NH", _, hlog, by simp [mkInstance, reveal_intermediate_key_nh, hNh]⟩
  · obtain ⟨-, hNh⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "NH", σ.NH⟫
        (mkInstance reveal_intermediate_key_nh.name (reveal_intermediate_key_nh.actions σ fr)
          (reveal_intermediate_key_nh.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inr (.inl hNh),
         by simp [mkInstance, reveal_intermediate_key_nh]⟩,
       fun _ _ hx => .inr (.inr (.inr (.inr (.inr (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_intermediate_key_nh, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho; subst ho
      have hamf := kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)
      rw [hNh]
      exact kdf_rev_pub (kdf_Inv hamf (kdf_Inv hamf (kdf_Inv hamf (pub_publishable _ _).1)))
        ⟨tr.length, σ.SUPI, pub "NH", _, hlog, by simp [mkInstance, reveal_intermediate_key_nh, hNh]⟩
  · obtain ⟨-, hNh⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "NH", σ.NH⟫
        (mkInstance reveal_intermediate_key_nh.name (reveal_intermediate_key_nh.actions σ fr)
          (reveal_intermediate_key_nh.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inr (.inr (.inl hNh)),
         by simp [mkInstance, reveal_intermediate_key_nh]⟩,
       fun _ _ hx => .inr (.inr (.inr (.inr (.inr (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_intermediate_key_nh, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho; subst ho
      have hamf1 := kdf_Inv (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)) (pub_publishable "0x01" tr').1
      rw [hNh]
      exact kdf_rev_pub (kdf_Inv hamf1 (pub_publishable "MAX_NAS_COUNT" tr').1)
        ⟨tr.length, σ.SUPI, pub "NH", _, hlog, by simp [mkInstance, reveal_intermediate_key_nh, hNh]⟩
  · obtain ⟨-, hNh⟩ := pair_inj' hd
    have hrev : revInv ⟪pub "NH", σ.NH⟫
        (mkInstance reveal_intermediate_key_nh.name (reveal_intermediate_key_nh.actions σ fr)
          (reveal_intermediate_key_nh.prems σ fr) hs).actions :=
      ⟨fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun _ hx => absurd (pair_inj' hx).1 (pub_ne (by decide)),
       fun x hx => by obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨σ.SUPI, K, hk.1, hs1.1, .inr (.inr (.inr hNh)),
         by simp [mkInstance, reveal_intermediate_key_nh]⟩,
       fun _ _ hx => .inr (.inr (.inr (.inr (.inr (pair_inj' hx).1.symm))))⟩
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha; simp only [reveal_intermediate_key_nh, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact hrev
    · intro o ho; simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho; subst ho
      have hamf1 := kdf_Inv (kdf_Inv (linv hle hk.2.1) (linv hle hs1.2.1)) (pub_publishable "0x01" tr').1
      rw [hNh]
      exact kdf_rev_pub (kdf_Inv hamf1 (kdf_Inv hamf1 (pub_publishable _ _).1))
        ⟨tr.length, σ.SUPI, pub "NH", _, hlog, by simp [mkInstance, reveal_intermediate_key_nh, hNh]⟩⟩

/-! ### Preparation phase -/

theorem sranHoReq_ok : RuleInvF sran_snd_ho_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SRAN σ.SRAN_ID σ.K_gNB σ.PDU_SESSION_ID σ.TRAN_ID)))
    (by simp [sran_snd_ho_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.SRAN_ID σ.CN_ID)))
    (by simp [sran_snd_ho_req])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hS, hKg, hp, hT⟩ := (h1 : σ.SRAN_ID.Publishable tr ∧ _ ∧ _ ∧ _)
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ho_req, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_snd_ho_req]⟩⟩
  intro c hc
  simp only [sran_snd_ho_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨lpub hle hS, linv hle hKg, lpub hle hT, lpub hle hp⟩
  · refine chan_pub (lpub hle hcid) (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle hT, tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle hS⟩), lpub hle hp⟩))⟩

theorem cnFwdOld_ok : RuleInvR pduUnique cn_fwd_ho_req_hkd_old_kamf
    (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems _ _
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.SRAN_ID σ.TRAN_ID
    σ.PDU_SESSION_ID_SRAN σ.NH σ.NCC σ.HN_ID))) (by simp [cn_fwd_ho_req_hkd_old_kamf])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2_TRAN σ.TRAN_ID σ.CN_ID)))
    (by simp [cn_fwd_ho_req_hkd_old_kamf])
  have h4 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_fwd_ho_req_hkd_old_kamf])
  have h6 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [cn_fwd_ho_req_hkd_old_kamf])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3 h4 h6
  obtain ⟨S', hs', hk', hC, hSR, hTR, hfTR, hpS, hH, hKamf, hNh, ⟨j1, hj1⟩, ⟨k1, hkd1⟩⟩ := h1
  have hcid : σ.cid_N2_TRAN.Publishable tr := (h3 : σ.cid_N2_TRAN.Publishable tr ∧ _ ∧ _).1
  have h4' : σ.PDU_SESSION_ID_SRAN.Publishable tr ∧ σ.CN_ID.Publishable tr ∧ supiOk σ.SUPI tr ∧
      σ.SRAN_ID.Publishable tr ∧ ∃ j, ActionAt tr.erase j
        (LAction.user (Action.CreatePDUSession σ.PDU_SESSION_ID_SRAN ⟪σ.CN_ID, σ.SUPI, σ.SRAN_ID⟫)) := h4
  obtain ⟨-, -, -, -, j2, hj2⟩ := h4'
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, cn_fwd_ho_req_hkd_old_kamf, ActInv.inv], fun tr' hle _ hlog hpduU =>
    ⟨?_, by simp [cn_fwd_ho_req_hkd_old_kamf]⟩⟩
  have hS_eq : S' = σ.SUPI := pdu_eq_supi hpduU (actionAt_later (Trace.erase.mono _ _ hle) hj1)
    (actionAt_later (Trace.erase.mono _ _ hle) hj2)
  subst hS_eq
  have hsP := supiOk_later hle hs'
  have hkP := seafOk_later hle hk'
  have hamf := kdf_Inv hkP.2.1 hsP.2.1
  have hkg0 := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
  have hnh1 := kdf_Inv hamf (kdf_Inv hamf hkg0)
  have hTR' := lpub hle hTR
  have hSR' := lpub hle hSR
  have hC' := lpub hle hC
  have hpS' := lpub hle hpS
  have hpT' := lpub hle h0
  have hu := union_pub (lpub hle h6) (pub_publishable "1" tr')
  have hcrT : ActionAt tr'.erase tr.length
      (LAction.user (Action.CreatePDUSession fr[0] ⟪σ.CN_ID, σ.SUPI, σ.TRAN_ID⟫)) :=
    ⟨_, hlog, by simp [mkInstance, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_old_kamf.PDU_SESSION_ID_TRAN]; rfl⟩
  have huc : ueCnAct tr'.erase σ.SUPI σ.CN_ID := ⟨tr.length, fr[0], σ.TRAN_ID, hcrT⟩
  intro c hc
  simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨σ.SUPI, hsP, hkP, hC', hSR', hTR', hfTR, hpS', hpT', lpub hle hH,
      ⟨j1, actionAt_later (Trace.erase.mono _ _ hle) hj1⟩,
      .inl ⟨hKamf, by simp only [cn_fwd_ho_req_hkd_old_kamf.K_gNB_star, cn_fwd_ho_req_hkd_old_kamf.NH_fresh, hNh, hKamf]⟩,
      ⟨k1, by rw [← hKamf]; exact actionAt_later (Trace.erase.mono _ _ hle) hkd1⟩⟩
  · exact .inr (.inl ⟨σ.K_SEAF, by simp only [cn_fwd_ho_req_hkd_old_kamf.NH_fresh, hNh, hKamf], hsP, hkP⟩)
  · exact .inr (.inr (.inr (.inl ⟨σ.K_SEAF, σ.TRAN_ID,
      by simp only [cn_fwd_ho_req_hkd_old_kamf.K_gNB_star, cn_fwd_ho_req_hkd_old_kamf.NH_fresh, hNh, hKamf],
      hsP, hkP, hfTR, hTR'.1⟩)))
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h4
  · exact ⟨hpT', hC', hsP, hTR', tr.length, hcrT⟩
  · refine ⟨lpub hle hcid, tuple_inv (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, by simp only [cn_fwd_ho_req_hkd_old_kamf.NH_fresh, hNh, hKamf]; exact hnh1,
        hu.1, (tuple_pub (by simp) (by simp [pub_publishable])).1,
        (tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨pub_publishable _ _, hSR'⟩)).1,
        hpS'.1⟩),
      fun x rest he => by
        obtain ⟨-, h2⟩ := pair_inj' he
        obtain ⟨rfl, -⟩ := pair_inj' h2
        simp only [cn_fwd_ho_req_hkd_old_kamf.NH_fresh, hNh, hKamf]; exact hnh1,
      fun tr'' hle2 hscC _ => tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _,
          by simp only [cn_fwd_ho_req_hkd_old_kamf.NH_fresh, hNh, hKamf]
             exact nh1_sc_pub (linv hle2 hkP.2.1) (linv hle2 hsP.2.1)
               (ueCnAct_later (Trace.erase.mono _ _ hle2) huc) hscC,
          lpub hle2 hu, tuple_pub (by simp) (by simp [pub_publishable]),
          tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨pub_publishable _ _, lpub hle2 hSR'⟩),
          lpub hle2 hpS'⟩)⟩⟩

theorem cnFwdNew_ok : RuleInvR pduUnique cn_fwd_ho_req_hkd_new_kamf
    (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems _ hte
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.SRAN_ID σ.TRAN_ID
    σ.PDU_SESSION_ID_SRAN σ.NH σ.NCC σ.HN_ID))) (by simp [cn_fwd_ho_req_hkd_new_kamf])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2_TRAN σ.TRAN_ID σ.CN_ID)))
    (by simp [cn_fwd_ho_req_hkd_new_kamf])
  have h5 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_fwd_ho_req_hkd_new_kamf])
  simp only [Prem.fact, stateInv_user] at h1 h4 h5
  obtain ⟨S', hs', hk', hC, hSR, hTR, hfTR, hpS, hH, hKamf, -, ⟨j1, hj1⟩, -⟩ := h1
  have hcid : σ.cid_N2_TRAN.Publishable tr := (h4 : σ.cid_N2_TRAN.Publishable tr ∧ _ ∧ _).1
  have h5' : σ.PDU_SESSION_ID_SRAN.Publishable tr ∧ σ.CN_ID.Publishable tr ∧ supiOk σ.SUPI tr ∧
      σ.SRAN_ID.Publishable tr ∧ ∃ j, ActionAt tr.erase j
        (LAction.user (Action.CreatePDUSession σ.PDU_SESSION_ID_SRAN ⟪σ.CN_ID, σ.SUPI, σ.SRAN_ID⟫)) := h5
  obtain ⟨-, -, -, -, j2, hj2⟩ := h5'
  obtain ⟨te, hle_te, -, hpdu_te⟩ := hte
  have hS_eq : S' = σ.SUPI := pdu_eq_supi hpdu_te (actionAt_later hle_te hj1) (actionAt_later hle_te hj2)
  subst hS_eq
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨?_, fun tr' hle _ hlog _ => ⟨?_, by simp [cn_fwd_ho_req_hkd_new_kamf]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun q hq => ?_, fun _ hq => absurd (pair_inj' hq).1 (pub_ne (by decide)),
      fun _ hq => absurd (pair_inj' hq).1 (pub_ne (by decide))⟩
    obtain ⟨-, rfl⟩ := pair_inj' hq
    exact .inr ⟨hKamf, rfl⟩
  · have hsP := supiOk_later hle hs'
    have hkP := seafOk_later hle hk'
    have hamf := kdf_Inv hkP.2.1 hsP.2.1
    have hamf1 := kdf_Inv hamf (pub_publishable "0x01" tr').1
    have hkg1 := kdf_Inv hamf1 (pub_publishable "MAX_NAS_COUNT" tr').1
    have hTR' := lpub hle hTR
    have hSR' := lpub hle hSR
    have hC' := lpub hle hC
    have hpS' := lpub hle hpS
    have hpT' := lpub hle h0
    have hcrT : ActionAt tr'.erase tr.length
        (LAction.user (Action.CreatePDUSession fr[0] ⟪σ.CN_ID, σ.SUPI, σ.TRAN_ID⟫)) :=
      ⟨_, hlog, by simp [mkInstance, cn_fwd_ho_req_hkd_new_kamf, cn_fwd_ho_req_hkd_new_kamf.PDU_SESSION_ID_TRAN]; rfl⟩
    have huc : ueCnAct tr'.erase σ.SUPI σ.CN_ID := ⟨tr.length, fr[0], σ.TRAN_ID, hcrT⟩
    have hkd : ActionAt tr'.erase tr.length
        (LAction.user (Action.KeyDerived ⟪pub "K_AMF", KDF (KDF σ.K_SEAF σ.SUPI) K01⟫ σ.K_SEAF (KDF σ.K_SEAF σ.SUPI) σ.SUPI)) :=
      ⟨_, hlog, by simp [mkInstance, cn_fwd_ho_req_hkd_new_kamf, cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf]⟩
    intro c hc
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨σ.SUPI, hsP, hkP, hC', hSR', hTR', hfTR, hpS', hpT', lpub hle hH,
        ⟨j1, actionAt_later (Trace.erase.mono _ _ hle) hj1⟩,
        .inr ⟨by simp only [cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf],
          by simp only [cn_fwd_ho_req_hkd_new_kamf.K_gNB_star, cn_fwd_ho_req_hkd_new_kamf.K_gNB_new,
            cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf]⟩,
        ⟨tr.length, by simp only [cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf]; exact hkd⟩⟩
    · exact .inr (.inr (.inr ⟨σ.K_SEAF,
        by simp only [cn_fwd_ho_req_hkd_new_kamf.NH_fresh, cn_fwd_ho_req_hkd_new_kamf.K_gNB_new,
          cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf], hsP, hkP⟩))
    · exact .inr (.inr (.inl ⟨σ.K_SEAF,
        by simp only [cn_fwd_ho_req_hkd_new_kamf.K_gNB_new, cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf],
        hsP, hkP⟩))
    · exact .inr (.inl ⟨σ.K_SEAF, by simp only [cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf], hsP, hkP⟩)
    · exact .inr (.inr (.inr (.inr ⟨σ.K_SEAF, σ.TRAN_ID,
        by simp only [cn_fwd_ho_req_hkd_new_kamf.K_gNB_star, cn_fwd_ho_req_hkd_new_kamf.K_gNB_new,
          cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf], hsP, hkP, hfTR, hTR'.1⟩)))
    · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h5
    · exact ⟨hpT', hC', hsP, hTR', tr.length, hcrT⟩
    · refine ⟨lpub hle hcid, tuple_inv (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable _ _).1,
          by simp only [cn_fwd_ho_req_hkd_new_kamf.K_gNB_new, cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf]; exact hkg1,
          (pub_publishable _ _).1, (tuple_pub (by simp) (by simp [pub_publishable])).1,
          (tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨pub_publishable _ _, hSR'⟩)).1,
          hpS'.1⟩),
        fun x rest he => by
          obtain ⟨-, h2⟩ := pair_inj' he
          obtain ⟨rfl, -⟩ := pair_inj' h2
          simp only [cn_fwd_ho_req_hkd_new_kamf.K_gNB_new, cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf]; exact hkg1,
        fun tr'' hle2 hscC _ => tuple_pub (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨pub_publishable _ _,
            by simp only [cn_fwd_ho_req_hkd_new_kamf.K_gNB_new, cn_fwd_ho_req_hkd_new_kamf.K_AMF_new, hKamf]
               exact kgnb1_sc_pub (linv hle2 hkP.2.1) (linv hle2 hsP.2.1)
                 (ueCnAct_later (Trace.erase.mono _ _ hle2) huc) hscC,
            pub_publishable _ _, tuple_pub (by simp) (by simp [pub_publishable]),
            tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨pub_publishable _ _, lpub hle2 hSR'⟩),
            lpub hle2 hpS'⟩)⟩⟩

theorem tranHoAck_ok : RuleInvF tran_rcv_ho_req_snd_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h3 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_N2 σ.CN_ID σ.TRAN_ID
    ⟪pub "ho_req", σ.NH, σ.NCC, ⟪pub "NASC", σ.K_AMF_change_flag⟫, σ.S2TTC, σ.PDU_SESSION_ID⟫)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h4 := hprems (Prem.linear (LFact.In σ.K_AMF_change_flag)) (by simp [tran_rcv_ho_req_snd_ack])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [tran_rcv_ho_req_snd_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3 h4 h5
  have hp : σ.PDU_SESSION_ID.Publishable tr := (h1 : σ.PDU_SESSION_ID.Publishable tr ∧ _ ∧ _ ∧ _ ∧ _).1
  obtain ⟨hcid, hTR, -⟩ := (h2 : σ.cid_N2.Publishable tr ∧ σ.TRAN_ID.Publishable tr ∧ _)
  obtain ⟨-, -, hparts, -⟩ := (h3 : chanInv σ.cid_N2 σ.CN_ID σ.TRAN_ID _ tr)
  have hnh : σ.NH.Invariant tr := hparts σ.NH _ rfl
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_ho_req_snd_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_rcv_ho_req_snd_ack]⟩⟩
  intro c hc
  simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact kdf_Inv (linv hle hnh) (linv hle hTR.1)
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h1
  · exact chan_pub (lpub hle hcid) (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle h5, tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle h4⟩), tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle hTR⟩), lpub hle hp⟩))⟩

theorem cnHoAck_ok : RuleInvF cn_rcv_ho_req_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.SRAN_ID σ.TRAN_ID σ.NASC σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_ho_req_ack])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_ho_req_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [cn_rcv_ho_req_ack]⟩⟩
  intro c hc
  simp only [cn_rcv_ho_req_ack, List.mem_singleton] at hc; subst hc
  exact cnHo_later hle h1⟩

/-! ### Execution phase (1/2) -/

theorem cnSndHoCmd_ok : RuleInvF cn_snd_ho_cmd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.SRAN_ID σ.TRAN_ID ⟪pub "TRAN", σ.TRAN_ID⟫ ⟪pub "NASC", σ.K_AMF_change_flag⟫
    σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID))) (by simp [cn_snd_ho_cmd])
  have h2 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_snd_ho_cmd])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.SRAN_ID σ.CN_ID))) (by simp [cn_snd_ho_cmd])
  have h4 := hprems (Prem.linear (LFact.In σ.K_AMF_change_flag)) (by simp [cn_snd_ho_cmd])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [cn_snd_ho_cmd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3 h4 h5
  have hcn : cnHo σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.SRAN_ID σ.TRAN_ID
      σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.HN_ID tr := h1
  have hcn' := hcn
  obtain ⟨-, -, -, -, -, hTR, -, hpS, -, -, -, -, -⟩ := hcn'
  have hcid : σ.cid_N2.Publishable tr := (h3 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, cn_snd_ho_cmd, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [cn_snd_ho_cmd]⟩⟩
  intro c hc
  simp only [cn_snd_ho_cmd, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact cnHo_later hle hcn
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h2
  · exact chan_pub (lpub hle hcid) (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle h5, tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle h4⟩), tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle hTR⟩), lpub hle hpS⟩))⟩

theorem sranFwdHoCmd_ok : RuleInvP sran_fwd_ho_cmd_snd_uplink_ran_status_transfer
    (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SRAN σ.SRAN_ID σ.K_gNB σ.TRAN_ID σ.PDU_SESSION_ID)))
    (by simp [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.SRAN_ID σ.CN_ID)))
    (by simp [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer])
  have h4 := hprems (Prem.linear (LFact.In σ.K_AMF_change_flag))
    (by simp [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC))
    (by simp [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h4 h5
  obtain ⟨-, hKg, hTR, -⟩ := (h1 : σ.SRAN_ID.Publishable tr ∧ σ.K_gNB.Invariant tr ∧ σ.TRAN_ID.Publishable tr ∧ _)
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  have hln : hs.length = 5 := by simpa [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer] using hlen
  have hst0 : (tr.erase.at? hs[0] : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_2_SRAN σ.SRAN_ID σ.K_gNB σ.TRAN_ID σ.PDU_SESSION_ID)⟩ := by
    have := hst (Prem.linear (LFact.user (Fact.St_2_SRAN σ.SRAN_ID σ.K_gNB σ.TRAN_ID σ.PDU_SESSION_ID)), hs[0])
      (by match hs, hln with | [u0, u1, u2, u3, u4], _ => simp [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer])
    simpa [Prem.fact] using this
  have hst2 : (tr.erase.at? hs[2] : Option (StE Fact)) =
      some ⟨LFact.user (Fact.RcvS σ.cid_N2 σ.CN_ID σ.SRAN_ID
        ⟪pub "ho_cmd", σ.NCC, ⟪pub "NASC", σ.K_AMF_change_flag⟫, σ.T2STC, σ.PDU_SESSION_ID⟫)⟩ := by
    have := hst (Prem.linear (LFact.user (Fact.RcvS σ.cid_N2 σ.CN_ID σ.SRAN_ID
        ⟪pub "ho_cmd", σ.NCC, ⟪pub "NASC", σ.K_AMF_change_flag⟫, σ.T2STC, σ.PDU_SESSION_ID⟫)), hs[2])
      (by match hs, hln with | [u0, u1, u2, u3, u4], _ => simp [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer])
    simpa [Prem.fact] using this
  refine ⟨by simp [eventInv_mkInstance, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact linv hle hKg
    · exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "uplink_ran_status_transfer" tr')
  · intro o ho
    simp only [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, List.mem_singleton] at ho; subst ho
    refine senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle h5, tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle h4⟩), tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub hle hTR⟩)⟩)) (linv hle hKg) ?_
    refine ⟨fun ncc flag T hm => ?_, fun hm => (pair_ne_pub hm).elim,
      fun hm => (pair_ne_pub hm).elim, fun g hm => (tag_ne (by decide) hm).elim⟩
    have hinj := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, rfl, hN, hT⟩ := hinj
    obtain ⟨-, rfl⟩ := pair_inj' hN
    obtain ⟨-, rfl⟩ := pair_inj' hT
    exact sranFwdHoCmd_later (Trace.erase.mono _ _ hle)
      ⟨hs[0], hs[2], σ.SRAN_ID, σ.PDU_SESSION_ID, σ.cid_N2, σ.CN_ID, σ.T2STC, hst0, hst2⟩⟩

theorem ueHoCmdOld_ok : RuleInvF ue_rcv_ho_cmd_old_kamf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have hfT : isFresh σ.TRAN_ID = true := by simp only [ue_rcv_ho_cmd_old_kamf] at hwf; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB σ.NH σ.NCC σ.SRAN_ID σ.CN_ID σ.HN_ID))) (by simp [ue_rcv_ho_cmd_old_kamf])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_cmd", union(σ.NCC, pub "1"),
    ⟪pub "NASC", pub "0"⟫, ⟪pub "TRAN", σ.TRAN_ID⟫⟫, σ.K_gNB))) (by simp [ue_rcv_ho_cmd_old_kamf])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨hs1, hk, hk0, hg, hC, hH, hKamf, hKg, hNh, k1, hkd1⟩ := h1
  have hm := senc_msg_inv h3
  have hTpair := tuple_args_inv hm ⟪pub "TRAN", σ.TRAN_ID⟫ (by simp)
  have hT : σ.TRAN_ID.Invariant tr := tuple_args_inv hTpair σ.TRAN_ID (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [ue_rcv_ho_cmd_old_kamf]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun x hx t hbind => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx
      simp only [ue_rcv_ho_cmd_old_kamf, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hbind
      obtain ⟨b, hb, hbe⟩ := hbind
      simp only [LAction.user.injEq] at hbe
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (cases hbe; done)
      injection hbe with _ ht
      subst ht
      exact ⟨σ.TRAN_ID, hfT, rfl, .inl ⟨hKamf, by simp only [ue_rcv_ho_cmd_old_kamf.NH_fresh, hNh, hKg]⟩⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun r hr => ?_,
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hr
      exact ⟨σ.SUPI, σ.K_SEAF, k1, by rw [hKg, hKamf], hs1, hk, by rw [← hKamf]; exact hkd1,
        by simp [ue_rcv_ho_cmd_old_kamf]⟩
  · intro c hc
    simp only [ue_rcv_ho_cmd_old_kamf, List.mem_singleton] at hc; subst hc
    exact ⟨supiOk_later hle hs1, seafOk_later hle hk, linv hle hk0, lpub hle hg,
      linv hle hT, hfT, lpub hle hC, lpub hle hH,
      .inl ⟨hKamf, by simp only [ue_rcv_ho_cmd_old_kamf.K_gNB_star, ue_rcv_ho_cmd_old_kamf.NH_fresh, hNh, hKg]⟩,
      ⟨tr.length, _, hlog, by simp [mkInstance, ue_rcv_ho_cmd_old_kamf]⟩,
      ⟨tr.length, _, hlog, by simp [mkInstance, ue_rcv_ho_cmd_old_kamf]⟩⟩⟩

theorem ueHoCmdNew_ok : RuleInvF ue_rcv_ho_cmd_new_kamf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have hfT : isFresh σ.TRAN_ID = true := by simp only [ue_rcv_ho_cmd_new_kamf] at hwf; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB σ.NH σ.NCC σ.SRAN_ID σ.CN_ID σ.HN_ID))) (by simp [ue_rcv_ho_cmd_new_kamf])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_cmd", pub "0",
    ⟪pub "NASC", pub "1"⟫, ⟪pub "TRAN", σ.TRAN_ID⟫⟫, σ.K_gNB))) (by simp [ue_rcv_ho_cmd_new_kamf])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨hs1, hk, hk0, hg, hC, hH, hKamf, hKg, -, k1, hkd1⟩ := h1
  have hm := senc_msg_inv h3
  have hTpair := tuple_args_inv hm ⟪pub "TRAN", σ.TRAN_ID⟫ (by simp)
  have hT : σ.TRAN_ID.Invariant tr := tuple_args_inv hTpair σ.TRAN_ID (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [ue_rcv_ho_cmd_new_kamf]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun q hq => ?_, fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hq
      exact .inr ⟨hKamf, rfl⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun x hx t hbind => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx
      simp only [ue_rcv_ho_cmd_new_kamf, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hbind
      obtain ⟨b, hb, hbe⟩ := hbind
      simp only [LAction.user.injEq] at hbe
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (cases hbe; done)
      injection hbe with _ ht
      subst ht
      exact ⟨σ.TRAN_ID, hfT, rfl, .inr ⟨by simp only [ue_rcv_ho_cmd_new_kamf.K_AMF_new, hKamf], rfl⟩⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun r hr => ?_,
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hr
      exact ⟨σ.SUPI, σ.K_SEAF, k1, by rw [hKg, hKamf], hs1, hk, by rw [← hKamf]; exact hkd1,
        by simp [ue_rcv_ho_cmd_new_kamf]⟩
  · intro c hc
    simp only [ue_rcv_ho_cmd_new_kamf, List.mem_singleton] at hc; subst hc
    exact ⟨supiOk_later hle hs1, seafOk_later hle hk, linv hle hk0, lpub hle hg,
      linv hle hT, hfT, lpub hle hC, lpub hle hH,
      .inr ⟨by simp only [ue_rcv_ho_cmd_new_kamf.K_AMF_new, hKamf],
        by simp only [ue_rcv_ho_cmd_new_kamf.K_gNB_star, ue_rcv_ho_cmd_new_kamf.K_gNB_new,
          ue_rcv_ho_cmd_new_kamf.K_AMF_new, hKamf]⟩,
      ⟨tr.length, _, hlog, by simp [mkInstance, ue_rcv_ho_cmd_new_kamf]⟩,
      ⟨tr.length, _, hlog, by simp [mkInstance, ue_rcv_ho_cmd_new_kamf]⟩⟩⟩

theorem cnStatus_ok : RuleInvF cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2_TRAN σ.TRAN_ID σ.CN_ID)))
    (by simp [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer])
  simp only [Prem.fact, stateInv_user] at h1 h3
  have hcid : σ.cid_N2_TRAN.Publishable tr := (h3 : σ.cid_N2_TRAN.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer]⟩⟩
  intro c hc
  simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact cnHo_later hle h1
  · exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "downlink_ran_status_transfer" tr')⟩

theorem ueHoConfirm_ok : RuleInvF ue_snd_ho_confirm (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB_star σ.NH σ.NCC σ.TRAN_ID σ.CN_ID σ.HN_ID))) (by simp [ue_snd_ho_confirm])
  simp only [Prem.fact, stateInv_user] at h1
  have hue : ueHo σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID σ.CN_ID σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, ue_snd_ho_confirm, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_snd_ho_confirm, List.mem_singleton] at hc; subst hc
    exact ueHo_later hle hue
  · intro o ho
    simp only [ue_snd_ho_confirm, List.mem_singleton] at ho; subst ho
    have hue' := ueHo_later hle hue
    refine senc_pub (by simpa [tuple] using pub_publishable "handover_confirm" tr') (ueHo_ks_Inv hue') ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨j, hj⟩, -⟩ := hue'
    exact ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun _ => ⟨σ.SUPI, σ.TRAN_ID, j, hj⟩,
      fun hm => absurd hm (pub_ne (by decide)), fun _ hm => (pair_ne_pub hm.symm).elim⟩⟩

theorem tranHoNotify_ok : RuleInvF tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_TRAN σ.TRAN_ID σ.K_gNB_star σ.SRAN_ID σ.PDU_SESSION_ID)))
    (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
  have h3 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  have hKs : σ.K_gNB_star.Invariant tr := h1
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]⟩⟩
  intro c hc
  simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact linv hle hKs
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h3
  · exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "handover_notify" tr')⟩

theorem cnHoNotify_ok : RuleInvF cn_rcv_ho_notify (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_5_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_ho_notify])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_ho_notify, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [cn_rcv_ho_notify]⟩⟩
  intro c hc
  simp only [cn_rcv_ho_notify, List.mem_singleton] at hc; subst hc
  exact cnHo_later hle h1⟩

/-! ### Mobility Registration Update -/

theorem ueRegReq_ok : RuleInvF ue_snd_registration_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB_star σ.NH σ.NCC σ.TRAN_ID σ.CN_ID σ.HN_ID))) (by simp [ue_snd_registration_req])
  simp only [Prem.fact, stateInv_user] at h1
  have hue : ueHo σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID σ.CN_ID σ.HN_ID tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_snd_registration_req, List.mem_singleton] at ha; subst ha
    exact hue.2.2.2.1
  · intro c hc
    simp only [ue_snd_registration_req, List.mem_singleton] at hc; subst hc
    exact ueHo_later hle hue
  · intro o ho
    simp only [ue_snd_registration_req, List.mem_singleton] at ho; subst ho
    have hue' := ueHo_later hle hue
    refine senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hue'.2.2.2.1⟩)) (ueHo_ks_Inv hue') ?_
    refine ⟨fun _ _ _ hm => (tag_ne (by decide) hm).elim, fun hm => (pair_ne_pub hm).elim,
      fun hm => (pair_ne_pub hm).elim, fun g hm => ?_⟩
    obtain ⟨-, rfl⟩ := pair_inj' hm
    exact ⟨tr.length, _, hlog, by simp [mkInstance, ue_snd_registration_req]⟩⟩

theorem tranRegReq_ok : RuleInvF tran_fwd_registration_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_TRAN σ.TRAN_ID σ.K_gNB_star σ.SRAN_ID)))
    (by simp [tran_fwd_registration_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_fwd_registration_req])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "MRU", σ.«5G_GUTI»⟫, σ.K_gNB_star)))
    (by simp [tran_fwd_registration_req])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  have hKs : σ.K_gNB_star.Invariant tr := h1
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  have hm : ⟪pub "MRU", σ.«5G_GUTI»⟫.Publishable tr := by
    rw [esenc] at h3
    rcases (senc_inv h3).2 with ⟨-, hpred⟩ | ⟨hmp, -⟩
    · obtain ⟨j, hj⟩ := hpred.2.2.2 σ.«5G_GUTI» rfl
      obtain ⟨_, _, _, hg⟩ := act_inv hinv hj
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, lpub (Trace.prefix_le tr j) hg⟩)
    · exact hmp
  refine ⟨by simp [eventInv_mkInstance, tran_fwd_registration_req, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_fwd_registration_req]⟩⟩
  intro c hc
  simp only [tran_fwd_registration_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact linv hle hKs
  · exact chan_pub (lpub hle hcid) (lpub hle hm)⟩

theorem cnRegAccept_ok : RuleInvF cn_rcv_registration_req_snd_registration_accept (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_6_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_registration_req_snd_registration_accept])
  simp only [Prem.fact, stateInv_user] at h1
  have hcn : cnHo σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.SRAN_ID σ.TRAN_ID
      σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_registration_req_snd_registration_accept, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [cn_rcv_registration_req_snd_registration_accept, List.mem_singleton] at hc; subst hc
    exact cnHo_later hle hcn
  · intro o ho
    simp only [cn_rcv_registration_req_snd_registration_accept, List.mem_singleton] at ho; subst ho
    refine senc_pub (by simpa [tuple] using pub_publishable "registration_accept" tr')
      (cnHo_kamf_Inv (cnHo_later hle hcn)) ?_
    exact ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun hm => absurd hm (pub_ne (by decide)),
      fun hm => absurd hm (pub_ne (by decide)), fun _ hm => (pair_ne_pub hm.symm).elim⟩⟩

theorem cnIdReqSuci_ok : RuleInvF cn_snd_identity_req_suci (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_6_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_snd_identity_req_suci])
  simp only [Prem.fact, stateInv_user] at h1
  have hcn : cnHo σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.SRAN_ID σ.TRAN_ID
      σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, cn_snd_identity_req_suci, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [cn_snd_identity_req_suci, List.mem_singleton] at hc; subst hc
    exact cnHo_later hle hcn
  · intro o ho
    simp only [cn_snd_identity_req_suci, List.mem_singleton] at ho; subst ho
    refine senc_pub (tuple_pub (by simp) (by simp [pub_publishable]))
      (cnHo_kamf_Inv (cnHo_later hle hcn)) ?_
    exact ⟨fun _ _ _ hm => (tag_ne (by decide) hm).elim, fun hm => (pair_ne_pub hm).elim,
      fun hm => (pair_ne_pub hm).elim, fun _ hm => (tag_ne (by decide) hm).elim⟩⟩

theorem ueIdRspSuci_ok : RuleInvF ue_rcv_identity_req_suci_snd_rsp (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB_star σ.NH σ.NCC σ.TRAN_ID σ.CN_ID σ.HN_ID))) (by simp [ue_rcv_identity_req_suci_snd_rsp])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.HN_ID σ.sk_HN)))
    (by simp [ue_rcv_identity_req_suci_snd_rsp])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.HN_ID σ.pk_HN)))
    (by simp [ue_rcv_identity_req_suci_snd_rsp])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  have hue : ueHo σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID σ.CN_ID σ.HN_ID tr := h1
  obtain ⟨hH, hsk, p1, hsk1, hH1⟩ := h2
  obtain ⟨sk', p2, hpk, -, hsk2, hH2⟩ := h3
  have hp_eq : p1 = p2 := by
    have h := freshAt_inj (hH1.symm.trans hH2)
    omega
  have hsk_eq : sk' = σ.sk_HN := by rw [hsk2, ← hp_eq, ← hsk1]
  subst hsk_eq
  have hR := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, ue_rcv_identity_req_suci_snd_rsp, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_rcv_identity_req_suci_snd_rsp, List.mem_singleton] at hc; subst hc
    exact ueHo_later hle hue
  · intro o ho
    simp only [ue_rcv_identity_req_suci_snd_rsp, List.mem_singleton] at ho; subst ho
    have hue' := ueHo_later hle hue
    have hsk' := skHnOk_later hle hsk
    have hs' := hue'.1
    have hR' := lpub hle hR
    have haenc : aenc(⟪σ.SUPI, fr[0]⟫, σ.pk_HN).Publishable tr' := by
      rw [hpk, eaenc, epk]
      refine aenc_publishable (tuple_inv (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hs'.2.1, hR'.1⟩)) hsk'.2.1 (Bytes.wellFormed_of_invariant _ _ hsk'.2.1) (.inl ⟨?_, ?_⟩)
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, fun T hT _ => by
          have := hR'.2 T hT trivial
          exact this⟩
        rw [hs'.2.2, hsk'.2.2]
        intro T hT ⟨k, X, hk⟩
        exact .inr ⟨tr.length, k, X, σ.sk_HN,
          actionAt_later hT ⟨_, hlog, by simp [mkInstance, ue_rcv_identity_req_suci_snd_rsp]⟩, hk⟩
      · refine ⟨fun _ _ _ hm => (fresh_ne_pub hs'.1 (tuple_head hm)).elim,
          fun hm => (pair_ne_pub hm).elim, fun hm => (pair_ne_pub hm).elim,
          fun _ hm => (fresh_ne_pub hs'.1 (pair_inj' hm).1).elim⟩
    refine senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨haenc, lpub hle hH⟩)⟩)) (ueHo_kamf_Inv hue') ?_
    exact ⟨fun _ _ _ hm => (tag_ne (by decide) hm).elim, fun hm => (pair_ne_pub hm).elim,
      fun hm => (pair_ne_pub hm).elim, fun _ hm => (tag_ne (by decide) hm).elim⟩⟩

theorem cnIdReqPei_ok : RuleInvF cn_rcv_identity_rsp_suci_snd_identity_req_pei (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_6a_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.«5G_GUTI» σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_identity_rsp_suci_snd_identity_req_pei])
  simp only [Prem.fact, stateInv_user] at h1
  have hcn : cnHo σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.SRAN_ID σ.TRAN_ID
      σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [cn_rcv_identity_rsp_suci_snd_identity_req_pei, List.mem_singleton] at hc; subst hc
    exact cnHo_later hle hcn
  · intro o ho
    simp only [cn_rcv_identity_rsp_suci_snd_identity_req_pei, List.mem_singleton] at ho; subst ho
    refine senc_pub (tuple_pub (by simp) (by simp [pub_publishable]))
      (cnHo_kamf_Inv (cnHo_later hle hcn)) ?_
    exact ⟨fun _ _ _ hm => (tag_ne (by decide) hm).elim, fun hm => (pair_ne_pub hm).elim,
      fun hm => (pair_ne_pub hm).elim, fun _ hm => (tag_ne (by decide) hm).elim⟩⟩

theorem ueIdRspPei_ok : RuleInvF ue_rcv_identity_req_pei_snd_rsp (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4a_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB_star σ.NH σ.NCC σ.TRAN_ID σ.CN_ID σ.HN_ID))) (by simp [ue_rcv_identity_req_pei_snd_rsp])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.UE σ.SUPI σ.PEI σ.CN_ID)))
    (by simp [ue_rcv_identity_req_pei_snd_rsp])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have hue : ueHo σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID σ.CN_ID σ.HN_ID tr := h1
  have hpei : σ.PEI.Publishable tr := (h2 : supiOk σ.SUPI tr ∧ σ.PEI.Publishable tr ∧ _).2.1
  refine ⟨by simp [eventInv_mkInstance, ue_rcv_identity_req_pei_snd_rsp, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_rcv_identity_req_pei_snd_rsp, List.mem_singleton] at hc; subst hc
    exact ueHo_later hle hue
  · intro o ho
    simp only [ue_rcv_identity_req_pei_snd_rsp, List.mem_singleton] at ho; subst ho
    refine senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle hpei⟩)) (ueHo_kamf_Inv (ueHo_later hle hue)) ?_
    exact ⟨fun _ _ _ hm => (tag_ne (by decide) hm).elim, fun hm => (pair_ne_pub hm).elim,
      fun hm => (pair_ne_pub hm).elim, fun _ hm => (tag_ne (by decide) hm).elim⟩⟩

theorem cnIdRspPeiAccept_ok : RuleInvF cn_rcv_identity_rsp_pei_snd_registration_accept (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_6b_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.«5G_GUTI» σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_identity_rsp_pei_snd_registration_accept])
  simp only [Prem.fact, stateInv_user] at h1
  have hcn : cnHo σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.SRAN_ID σ.TRAN_ID
      σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_identity_rsp_pei_snd_registration_accept, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [cn_rcv_identity_rsp_pei_snd_registration_accept, List.mem_singleton] at hc; subst hc
    exact cnHo_later hle hcn
  · intro o ho
    simp only [cn_rcv_identity_rsp_pei_snd_registration_accept, List.mem_singleton] at ho; subst ho
    refine senc_pub (by simpa [tuple] using pub_publishable "registration_accept" tr')
      (cnHo_kamf_Inv (cnHo_later hle hcn)) ?_
    exact ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun hm => absurd hm (pub_ne (by decide)),
      fun hm => absurd hm (pub_ne (by decide)), fun _ hm => (pair_ne_pub hm.symm).elim⟩⟩

theorem ueRegCompl1_ok : RuleInvF ue_rcv_registration_accept_snd_registration_complete_1 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4b_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB_star σ.NH σ.NCC σ.TRAN_ID σ.CN_ID σ.HN_ID)))
    (by simp [ue_rcv_registration_accept_snd_registration_complete_1])
  simp only [Prem.fact, stateInv_user] at h1
  have hue : ueHo σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID σ.CN_ID σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, ue_rcv_registration_accept_snd_registration_complete_1, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_rcv_registration_accept_snd_registration_complete_1, List.mem_singleton] at hc; subst hc
    obtain ⟨hs', -, hk0', hg', -, -, hC', hH', -, -, -⟩ := ueHo_later hle hue
    exact ⟨hs', hk0', hg', hC', hH'⟩
  · intro o ho
    simp only [ue_rcv_registration_accept_snd_registration_complete_1, List.mem_singleton] at ho; subst ho
    have hue' := ueHo_later hle hue
    refine senc_pub (by simpa [tuple] using pub_publishable "registration_complete" tr') (ueHo_kamf_Inv hue') ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨j, hj⟩⟩ := hue'
    exact ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun hm => absurd hm (pub_ne (by decide)),
      fun _ => ⟨σ.SUPI, σ.CN_ID, j, hj⟩, fun _ hm => (pair_ne_pub hm.symm).elim⟩⟩

theorem ueRegCompl2_ok : RuleInvF ue_rcv_registration_accept_snd_registration_complete_2 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF
    σ.K_AMF σ.K_gNB_star σ.NH σ.NCC σ.TRAN_ID σ.CN_ID σ.HN_ID)))
    (by simp [ue_rcv_registration_accept_snd_registration_complete_2])
  simp only [Prem.fact, stateInv_user] at h1
  have hue : ueHo σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star σ.TRAN_ID σ.CN_ID σ.HN_ID tr := h1
  refine ⟨by simp [eventInv_mkInstance, ue_rcv_registration_accept_snd_registration_complete_2, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_rcv_registration_accept_snd_registration_complete_2, List.mem_singleton] at hc; subst hc
    obtain ⟨hs', -, hk0', hg', -, -, hC', hH', -, -, -⟩ := ueHo_later hle hue
    exact ⟨hs', hk0', hg', hC', hH'⟩
  · intro o ho
    simp only [ue_rcv_registration_accept_snd_registration_complete_2, List.mem_singleton] at ho; subst ho
    have hue' := ueHo_later hle hue
    refine senc_pub (by simpa [tuple] using pub_publishable "registration_complete" tr') (ueHo_kamf_Inv hue') ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨j, hj⟩⟩ := hue'
    exact ⟨fun _ _ _ hm => (pair_ne_pub hm.symm).elim, fun hm => absurd hm (pub_ne (by decide)),
      fun _ => ⟨σ.SUPI, σ.CN_ID, j, hj⟩, fun _ hm => (pair_ne_pub hm.symm).elim⟩⟩

theorem cnRegCompl_ok : RuleInvF cn_rcv_registration_complete_snd_rrc_iai (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_7_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.«5G_GUTI» σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_registration_complete_snd_rrc_iai])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [cn_rcv_registration_complete_snd_rrc_iai])
  have h3 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_rcv_registration_complete_snd_rrc_iai])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_registration_complete_snd_rrc_iai, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [cn_rcv_registration_complete_snd_rrc_iai]⟩⟩
  intro c hc
  simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact cnHo_later hle h1
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h3
  · exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "rrc_inactive_assistance_information" tr')⟩

theorem tranRrcIai_ok : RuleInvF tran_rcv_rrc_iai (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_rrc_iai, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_rcv_rrc_iai]⟩⟩
  intro c hc
  simp only [tran_rcv_rrc_iai, List.mem_singleton] at hc; subst hc; trivial⟩

/-! ### Execution phase (2/2) and next handover -/

theorem cnRelCmd_ok : RuleInvF cn_snd_ue_context_release_cmd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_8_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.«5G_GUTI» σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_snd_ue_context_release_cmd])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.SRAN_ID σ.CN_ID)))
    (by simp [cn_snd_ue_context_release_cmd])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, cn_snd_ue_context_release_cmd, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [cn_snd_ue_context_release_cmd]⟩⟩
  intro c hc
  simp only [cn_snd_ue_context_release_cmd, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact cnHo_later hle h1
  · exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "ue_context_release_command" tr')⟩

theorem sranRelCompl_ok : RuleInvF sran_rcv_ue_context_release_cmd_snd_complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.SRAN_ID σ.CN_ID)))
    (by simp [sran_rcv_ue_context_release_cmd_snd_complete])
  simp only [Prem.fact, stateInv_user] at h2
  have hcid : σ.cid_N2.Publishable tr := (h2 : σ.cid_N2.Publishable tr ∧ _ ∧ _).1
  refine ⟨by simp [eventInv_mkInstance, sran_rcv_ue_context_release_cmd_snd_complete, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [sran_rcv_ue_context_release_cmd_snd_complete]⟩⟩
  intro c hc
  simp only [sran_rcv_ue_context_release_cmd_snd_complete, List.mem_singleton] at hc; subst hc
  exact chan_pub (lpub hle hcid) (by simpa [tuple] using pub_publishable "ue_context_release_complete" tr')⟩

theorem cnRelCompl_ok : RuleInvR pduUnique cn_rcv_ue_context_release_complete
    (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ hte
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_9_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.K_gNB_star
    σ.«5G_GUTI» σ.SRAN_ID σ.TRAN_ID σ.PDU_SESSION_ID_SRAN σ.PDU_SESSION_ID_TRAN σ.NH σ.NCC σ.HN_ID)))
    (by simp [cn_rcv_ue_context_release_complete])
  have h3 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_rcv_ue_context_release_complete])
  simp only [Prem.fact, stateInv_user] at h1 h3
  obtain ⟨S', hs', hk', hC, -, -, hfTR, -, hpT, hH, ⟨j1, hj1⟩, hkeys, ⟨k1, hkd1⟩⟩ := h1
  have h3' : σ.PDU_SESSION_ID_SRAN.Publishable tr ∧ σ.CN_ID.Publishable tr ∧ supiOk σ.SUPI tr ∧
      σ.SRAN_ID.Publishable tr ∧ ∃ j, ActionAt tr.erase j
        (LAction.user (Action.CreatePDUSession σ.PDU_SESSION_ID_SRAN ⟪σ.CN_ID, σ.SUPI, σ.SRAN_ID⟫)) := h3
  obtain ⟨-, -, -, -, j2, hj2⟩ := h3'
  obtain ⟨te, hle_te, -, hpdu_te⟩ := hte
  have hS_eq : S' = σ.SUPI := pdu_eq_supi hpdu_te (actionAt_later hle_te hj1) (actionAt_later hle_te hj2)
  subst hS_eq
  refine ⟨?_, fun tr' hle _ _ _ => ⟨?_, by simp [cn_rcv_ue_context_release_complete]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [cn_rcv_ue_context_release_complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun p hp => ?_,
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hp
      exact ⟨σ.SUPI, hk', by simp [cn_rcv_ue_context_release_complete]⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun q hq => ?_,
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hq
      exact ⟨σ.SUPI, σ.K_SEAF, hkeys.imp And.left And.left, hs', hk',
        by simp [cn_rcv_ue_context_release_complete]⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun r hr => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' hr
      exact ⟨σ.SUPI, σ.K_SEAF, σ.CN_ID, σ.TRAN_ID, σ.K_AMF, k1, hs', hk', hfTR, hkeys, hkd1,
        ⟨j1, σ.PDU_SESSION_ID_SRAN, σ.SRAN_ID, hj1⟩,
        by simp [cn_rcv_ue_context_release_complete],
        by simp [cn_rcv_ue_context_release_complete]⟩
    · refine ⟨fun s hs => ?_, fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hs
      exact ⟨hs', by simp [cn_rcv_ue_context_release_complete]⟩
  · intro c hc
    simp only [cn_rcv_ue_context_release_complete, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨lpub hle hC, lpub hle hpT, lpub hle hH⟩
    · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID_SRAN σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h3⟩

theorem nextHo_ok : RuleInvF init_next_handover (fun σ _ => (fun v => seafLabel σ.SUPI v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h2 := hprems (Prem.linear (LFact.user (Fact.St_5_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial
    σ.TRAN_ID σ.CN_ID σ.HN_ID))) (by simp [init_next_handover])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.RAN_ID))) (by simp [init_next_handover])
  have h6 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.TRAN_ID)))
    (by simp [init_next_handover])
  simp only [Prem.fact, stateInv_user] at h2 h4 h6
  obtain ⟨hs1, hk0, hg, hC, hH⟩ := (h2 : supiOk σ.SUPI tr ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨hR, hfR⟩ := (h4 : σ.RAN_ID.Publishable tr ∧ _)
  have h6' : σ.PDU_SESSION_ID.Publishable tr ∧ σ.CN_ID.Publishable tr ∧ supiOk σ.SUPI tr ∧
      σ.TRAN_ID.Publishable tr ∧ ∃ j, ActionAt tr.erase j
        (LAction.user (Action.CreatePDUSession σ.PDU_SESSION_ID ⟪σ.CN_ID, σ.SUPI, σ.TRAN_ID⟫)) := h6
  obtain ⟨hp, -, -, hTR, j1, hj1⟩ := h6'
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = seafLabel σ.SUPI fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have hf0 : isFresh fr[0] = true := (hpos 0 (by decide)).1
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [init_next_handover]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [init_next_handover, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun q hq => ?_, fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)),
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hq; exact .inl ⟨rfl, rfl⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun x hx => ?_,
        fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' hx; exact ⟨rfl, rfl⟩
  · have hs' := supiOk_later hle hs1
    have hk : seafOk σ.SUPI fr[0] tr' := ⟨hf0, linv hle h0.1,
      by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
    have hamf := kdf_Inv hk.2.1 hs'.2.1
    have hkg := kdf_Inv hamf (pub_publishable "MAX_NAS_COUNT" tr').1
    have hkd : ActionAt tr'.erase tr.length
        (LAction.user (Action.KeyDerived ⟪pub "K_AMF", KDF fr[0] σ.SUPI⟫ fr[0] (KDF fr[0] σ.SUPI) σ.SUPI)) :=
      ⟨_, hlog, by simp [mkInstance, init_next_handover, init_next_handover.K_AMF, init_next_handover.K_SEAF]; exact .inl ⟨rfl, rfl, rfl⟩⟩
    intro c hc
    simp only [init_next_handover, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hs', fr[0], rfl, hk⟩
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact .inr (.inr (.inl ⟨fr[0], rfl, hs', hk⟩))
    · exact .inl ⟨fr[0], rfl, hs', hk⟩
    · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.TRAN_ID) _ _ hle h6
    · exact ⟨lpub hle hTR, hkg, lpub hle hp, lpub hle hR⟩
    · exact ⟨hs', hk, linv hle hk0, lpub hle hg, lpub hle hC, lpub hle hH, rfl, rfl, rfl, tr.length, hkd⟩
    · exact ⟨σ.SUPI, hs', hk, lpub hle hC, lpub hle hTR, lpub hle hR, hfR, lpub hle hp, lpub hle hH,
        rfl, rfl, ⟨j1, actionAt_later (Trace.erase.mono _ _ hle) hj1⟩, ⟨tr.length, hkd⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR pduUnique r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_ok.toR⟩
  · exact ⟨_, receive_ok.toR⟩
  · exact ⟨_, cin_ok.toR⟩
  · exact ⟨_, cout_ok.toR⟩
  · exact ⟨_, initCN_ok.toR⟩
  · exact ⟨_, initHN_ok.toR⟩
  · exact ⟨_, initRAN_ok.toR⟩
  · exact ⟨_, createUE_ok.toR⟩
  · exact ⟨_, initUE_ok.toR⟩
  · exact ⟨_, connN2_ok.toR⟩
  · exact ⟨_, revSkHn_ok.toR⟩
  · exact ⟨_, revSupi_ok.toR⟩
  · exact ⟨_, revSeaf_ok.toR⟩
  · exact ⟨_, revAmf_ok.toR⟩
  · exact ⟨_, revGnb_ok.toR⟩
  · exact ⟨_, revNh_ok.toR⟩
  · exact ⟨_, sranHoReq_ok.toR⟩
  · exact ⟨_, cnFwdOld_ok⟩
  · exact ⟨_, cnFwdNew_ok⟩
  · exact ⟨_, tranHoAck_ok.toR⟩
  · exact ⟨_, cnHoAck_ok.toR⟩
  · exact ⟨_, cnSndHoCmd_ok.toR⟩
  · exact ⟨_, sranFwdHoCmd_ok.toR⟩
  · exact ⟨_, ueHoCmdOld_ok.toR⟩
  · exact ⟨_, ueHoCmdNew_ok.toR⟩
  · exact ⟨_, cnStatus_ok.toR⟩
  · exact ⟨_, ueHoConfirm_ok.toR⟩
  · exact ⟨_, tranHoNotify_ok.toR⟩
  · exact ⟨_, cnHoNotify_ok.toR⟩
  · exact ⟨_, ueRegReq_ok.toR⟩
  · exact ⟨_, tranRegReq_ok.toR⟩
  · exact ⟨_, cnRegAccept_ok.toR⟩
  · exact ⟨_, cnIdReqSuci_ok.toR⟩
  · exact ⟨_, ueIdRspSuci_ok.toR⟩
  · exact ⟨_, cnIdReqPei_ok.toR⟩
  · exact ⟨_, ueIdRspPei_ok.toR⟩
  · exact ⟨_, cnIdRspPeiAccept_ok.toR⟩
  · exact ⟨_, ueRegCompl1_ok.toR⟩
  · exact ⟨_, ueRegCompl2_ok.toR⟩
  · exact ⟨_, cnRegCompl_ok.toR⟩
  · exact ⟨_, tranRrcIai_ok.toR⟩
  · exact ⟨_, cnRelCmd_ok.toR⟩
  · exact ⟨_, sranRelCompl_ok.toR⟩
  · exact ⟨_, cnRelCompl_ok⟩
  · exact ⟨_, nextHo_ok.toR⟩

/-! ## `pduUnique`, `ue_cn_unique`, and the trace invariant -/

section OriginHelpers

variable {es : List (Entry Fact Action)}

private theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

private theorem create_pdu_step (hes : ReachableE rules es) {a : Nat} {p q : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.CreatePDUSession p q))) :
    ∃ (pre : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat) (k : Nat)
      (_ : k < r.nFresh), StepAt rules es pre r σ hs ∧
      p = freshValue (pre.length + k) 32 ∧
      Action.CreatePDUSession p q ∈ r.actions σ (freshVec pre.length r.nFresh) ∧
      ∀ q', Action.CreatePDUSession p q' ∈ r.actions σ (freshVec pre.length r.nFresh) → q' = q := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · have hact' := hact
    simp only [init_UE, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, init_UE, σ, hs, 2, by decide, hstep, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [init_UE] using hq'
  · have hact' := hact
    simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_fwd_ho_req_hkd_old_kamf, σ, hs, 0, by decide, hstep, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [cn_fwd_ho_req_hkd_old_kamf] using hq'
  · have hact' := hact
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_fwd_ho_req_hkd_new_kamf, σ, hs, 0, by decide, hstep, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [cn_fwd_ho_req_hkd_new_kamf] using hq'

theorem pduUnique_of_reachable {tr : ExecTrace} (h : tr.Reachable (theoryTransition rules)) :
    pduUnique tr := by
  intro p q r i j hi hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, R, σ, hs, k, hk, hst, hp, -, hq⟩ := create_pdu_step hes hi
  obtain ⟨pre', R', σ', hs', k', hk', hst', hp', hm', -⟩ := create_pdu_step hes hj
  obtain ⟨hl, rfl, rfl⟩ := hst.fresh_unique rule_names_nodup hst' hk hk' (hp.symm.trans hp')
  have h1 := hst.event
  have h2 := hst'.event
  rw [← hl, h1] at h2
  simp only [Option.some.injEq, Entry.ev.injEq] at h2
  have hacts := congrArg RuleInstance.actions h2
  simp only [Rule.instAt, mkInstance] at hacts
  rw [← hl] at hm'
  have hmem : LAction.user (Action.CreatePDUSession p r) ∈
      (R.actions σ' (freshVec pre.length R.nFresh)).map LAction.user := List.mem_map_of_mem hm'
  rw [← hacts] at hmem
  obtain ⟨a, ha, he⟩ := List.mem_map.1 hmem
  simp only [LAction.user.injEq] at he
  subst he
  exact (hq r ha).symm

/-- Every stored `Fact.UE S P C` comes from `create_UE` with `S` as its fresh value `fr[0]`. -/
theorem ue_fact_origin (hes : ReachableE rules es) {t : Nat} {S P C : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.UE S P C)))) :
    ∃ (pre : List (Entry Fact Action)) (σ : create_UE.Vars) (hs : List Nat),
      StepAt rules es pre create_UE σ hs ∧ S = freshValue (pre.length + 0) 32 ∧ C = σ.CN_ID := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [create_UE, List.mem_singleton, Fact.UE.injEq] at hm
  obtain ⟨rfl, -, rfl⟩ := hm
  exact ⟨pre, σ, hs, hstep, freshVec_get _ _ 0 (by decide), rfl⟩

/-- A UE `S` is registered with a unique core network `C`. -/
theorem ue_fact_cn_unique (hes : ReachableE rules es) {t1 t2 : Nat} {S P1 P2 C1 C2 : Bytes}
    (h1 : es[t1]? = some (.st (.user (Fact.UE S P1 C1))))
    (h2 : es[t2]? = some (.st (.user (Fact.UE S P2 C2)))) : C1 = C2 := by
  obtain ⟨pre1, σ1, hs1, hst1, hS1, rfl⟩ := ue_fact_origin hes h1
  obtain ⟨pre2, σ2, hs2, hst2, hS2, rfl⟩ := ue_fact_origin hes h2
  obtain ⟨hl, -, -⟩ := hst1.fresh_unique rule_names_nodup hst2 (by decide) (by decide) (hS1.symm.trans hS2)
  have hc := hst1.conc_eq hst2 hl 0 (by simp [create_UE]) (by simp [create_UE])
  simp only [create_UE, List.getElem_cons_zero, Fact.UE.injEq] at hc
  exact hc.2.2

/-- Every stored `PDU_Session(p, C, S, R)` has a stored `Fact.UE S P C`. -/
theorem ue_of_pdu (hes : ReachableE rules es) {C S : Bytes} :
    ∀ t : Nat, ∀ p R : Bytes, es[t]? = some (Entry.st (LFact.user (Fact.PDU_Session p C S R))) →
      ∃ (k : Nat) (P : Bytes), es[k]? = some (Entry.st (LFact.user (Fact.UE S P C))) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro p R ht
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [init_UE])
    simp only [init_UE, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', σ.PEI, hf'⟩
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨t', hlt, hf'⟩ := prem_get hstep 3 (by simp [cn_fwd_ho_req_hkd_old_kamf])
      simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ih t' (by omega) _ _ hf'
    · obtain ⟨t', hlt, hf'⟩ := prem_get hstep 3 (by simp [cn_fwd_ho_req_hkd_old_kamf])
      simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ih t' (by omega) _ _ hf'
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [cn_fwd_ho_req_hkd_new_kamf])
      simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ⟨t', σ.PEI, hf'⟩
    · obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [cn_fwd_ho_req_hkd_new_kamf])
      simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ⟨t', σ.PEI, hf'⟩
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) _ _ hf'
  · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [cn_snd_ho_cmd])
    simp only [cn_snd_ho_cmd, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) _ _ hf'
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
    simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) _ _ hf'
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_registration_complete_snd_rrc_iai])
    simp only [cn_rcv_registration_complete_snd_rrc_iai, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) _ _ hf'
  · simp only [cn_rcv_ue_context_release_complete, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_ue_context_release_complete])
    simp only [cn_rcv_ue_context_release_complete, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) _ _ hf'
  · simp only [init_next_handover, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', -, hf'⟩ := prem_get hstep 4 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', σ.PEI, hf'⟩

/-- Every `CreatePDUSession(p, <C, S, R>)` has a stored `Fact.UE S P C`. -/
theorem ue_of_createPdu (hes : ReachableE rules es) {a : Nat} {p C S R : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.CreatePDUSession p ⟪C, S, R⟫))) :
    ∃ (k : Nat) (P : Bytes), es[k]? = some (Entry.st (LFact.user (Fact.UE S P C))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [init_UE, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    have hinj := tuple_inj sig_known rfl (by simp) hact.2
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨rfl, rfl, -⟩ := hinj
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [init_UE])
    simp only [init_UE, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', σ.PEI, hf'⟩
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    have hinj := tuple_inj sig_known rfl (by simp) hact.2
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨rfl, rfl, -⟩ := hinj
    obtain ⟨t', -, hf'⟩ := prem_get hstep 3 (by simp [cn_fwd_ho_req_hkd_old_kamf])
    simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ue_of_pdu hes t' _ _ hf'
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    have hinj := tuple_inj sig_known rfl (by simp) hact.2
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨rfl, rfl, -⟩ := hinj
    obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [cn_fwd_ho_req_hkd_new_kamf])
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', σ.PEI, hf'⟩

/-- Two `ueCnAct` witnesses for the same UE `S` name the same core network. -/
theorem ueCnAct_unique {tr : ExecTrace} (hr : tr.Reachable (theoryTransition rules))
    {S C1 C2 : Bytes} (h1 : ueCnAct tr S C1) (h2 : ueCnAct tr S C2) : C1 = C2 := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨j1, p1, R1, hj1⟩ := h1
  obtain ⟨j2, p2, R2, hj2⟩ := h2
  obtain ⟨k1, P1, hk1⟩ := ue_of_createPdu hes hj1
  obtain ⟨k2, P2, hk2⟩ := ue_of_createPdu hes hj2
  exact ue_fact_cn_unique hes hk1 hk2

end OriginHelpers

/-- Every reachable trace of `5G_n2_handover` admits a `ProofTrace` satisfying the invariant. -/
theorem reachable_n2_inv (tr : ExecTrace) (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  invariant_of_restricted rules pduUnique pduUnique_prefixClosed rules_ok tr h (pduUnique_of_reachable h)

/-! ## Decoding corrupt key labels -/

theorem k_amf0_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF K S).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (supiLabel S).IsCorrupt trP.erase) := by
  rw [show KDF K S = app sig "KDF" [K, S] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hKc, hSc, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨K', S', C, heq, -, -⟩ | ⟨K', S', C, heq, -, -⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2.2 t (app sig "KDF" [K, S]) rfl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', -, -, hform, hmem⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | he
        · obtain ⟨rfl, rfl⟩ := kdf_inj he
          exact .inl ⟨j, ri, hri, hmem⟩
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, -, he⟩ | ⟨T, -, he⟩
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.2.1 _ rfl
        rcases hform with he | he | he | he
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hk.1)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.1 (fresh_ne_kdf hk.1)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.1 (fresh_ne_kdf hk.1)
  · rw [hk.2.2] at hKc
    rw [hs.2.2] at hSc
    exact .inr ⟨hKc, hSc⟩

theorem k_amf1_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF (KDF K S) K01).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF (KDF K S) K01⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (supiLabel S).IsCorrupt trP.erase) := by
  rw [show KDF (KDF K S) K01 = app sig "KDF" [KDF K S, K01] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hamf_c, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨K', S', C, heq, -, -⟩ | ⟨K', S', C, heq, -, -⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', hfK', -, hform, hmem⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | he
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
        · obtain ⟨h1, -⟩ := kdf_inj he
          obtain ⟨rfl, rfl⟩ := kdf_inj h1
          exact .inl ⟨j, ri, hri, hmem⟩
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, hfT, he⟩ | ⟨T, hfT, he⟩
        · exact absurd (kdf_inj he).2 (pub_ne (by decide))
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT |>.symm)
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.2.1 _ rfl
        rcases hform with he | he | he | he
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · exact absurd (kdf_inj he).2 (pub_ne (by decide))
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 (pub_ne (by decide))
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 kdf_ne_pub.symm
  · exact .inr (k_amf0_corrupt hinv hs hk hamf_c)

theorem k_gnb0_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF (KDF K S) MAX).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_gNB", KDF (KDF K S) MAX⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (supiLabel S).IsCorrupt trP.erase) := by
  rw [show KDF (KDF K S) MAX = app sig "KDF" [KDF K S, MAX] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hamf_c, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨K', S', C, heq, -, -⟩ | ⟨K', S', C, heq, -, -⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', hfK', -, hform, -⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | he
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
        · exact absurd (kdf_inj he).2 (pub_ne (by decide))
      · obtain ⟨S', K', -, -, hform, hmem⟩ := hrev.2.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, hfT, he⟩ | ⟨T, hfT, he⟩
        · obtain ⟨h1, -⟩ := kdf_inj he
          obtain ⟨rfl, rfl⟩ := kdf_inj h1
          exact .inl ⟨j, ri, hri, hmem⟩
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT |>.symm)
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.2.1 _ rfl
        rcases hform with he | he | he | he
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · exact absurd (kdf_inj (kdf_inj he).1).1 (fresh_ne_kdf hk.1)
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd (kdf_inj heq).1 (fresh_ne_kdf hk.1)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 kdf_ne_pub.symm
  · exact .inr (k_amf0_corrupt hinv hs hk hamf_c)

theorem k_gnb1_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF (KDF (KDF K S) K01) MAX).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "NH", KDF (KDF (KDF K S) K01) MAX⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF (KDF K S) K01⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (supiLabel S).IsCorrupt trP.erase) ∨
    (∃ C, ueCnAct trP.erase S C ∧ scRev trP.erase C) := by
  rw [show KDF (KDF (KDF K S) K01) MAX = app sig "KDF" [KDF (KDF K S) K01, MAX] from rfl,
    ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hamf1_c, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨K', S', C, heq, hu, hsc⟩ | ⟨K', S', C, heq, -, -⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', hfK', -, hform, -⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | he
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
        · exact absurd (kdf_inj he).2 (pub_ne (by decide))
      · obtain ⟨S', K', hfK', -, hform, -⟩ := hrev.2.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, hfT, he⟩ | ⟨T, hfT, he⟩
        · exact absurd (kdf_inj (kdf_inj he).1).1 (fresh_ne_kdf hfK' |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT |>.symm)
      · obtain ⟨S', K', hfK', -, hform, hmem⟩ := hrev.2.2.2.2.2.1 _ rfl
        rcases hform with he | he | he | he
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
        · obtain ⟨h1, -⟩ := kdf_inj he
          obtain ⟨h2, -⟩ := kdf_inj h1
          obtain ⟨rfl, rfl⟩ := kdf_inj h2
          exact .inl ⟨j, ri, hri, hmem⟩
        · exact absurd (kdf_inj he).2 kdf_ne_pub.symm
    · simp only [List.cons.injEq, and_true] at heq
      obtain ⟨h1, -⟩ := kdf_inj heq
      obtain ⟨rfl, rfl⟩ := kdf_inj h1
      exact .inr (.inr (.inr (.inr ⟨C, hu, hsc⟩)))
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 kdf_ne_pub.symm
  · rcases k_amf1_corrupt hinv hs hk hamf1_c with h1 | h2 | h3
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h2))
    · exact .inr (.inr (.inr (.inl h3)))

theorem nh1_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP)
    (hc : ((KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S
      ⟪pub "NH", KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (supiLabel S).IsCorrupt trP.erase) ∨
    (∃ C, ueCnAct trP.erase S C ∧ scRev trP.erase C) := by
  rw [show KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX)) =
      app sig "KDF" [KDF K S, KDF (KDF K S) (KDF (KDF K S) MAX)] from rfl,
    ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨hamf_c, -⟩
  · rcases hlab with ⟨j, X, t, hj⟩ | ⟨K', S', C, heq, -, -⟩ | ⟨K', S', C, heq, hu, hsc⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', hfK', -, hform, -⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | he
        · exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
        · exact absurd (kdf_inj he).2 kdf_ne_pub
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.1 _ rfl
        rcases hform with he | ⟨T, hfT, he⟩ | ⟨T, hfT, he⟩
        · exact absurd (kdf_inj he).2 kdf_ne_pub
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT |>.symm)
      · obtain ⟨S', K', -, -, hform, hmem⟩ := hrev.2.2.2.2.2.1 _ rfl
        rcases hform with he | he | he | he
        · exact absurd (kdf_inj (kdf_inj he).2).2 kdf_ne_pub
        · obtain ⟨h1, -⟩ := kdf_inj he
          obtain ⟨rfl, rfl⟩ := kdf_inj h1
          exact .inl ⟨j, ri, hri, hmem⟩
        · exact absurd (kdf_inj he).2 kdf_ne_pub
        · exact absurd (kdf_inj (kdf_inj he).1).1 (fresh_ne_kdf hk.1)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 kdf_ne_pub
    · simp only [List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := kdf_inj heq.1
      exact .inr (.inr (.inr ⟨C, hu, hsc⟩))
  · rcases k_amf0_corrupt hinv hs hk hamf_c with h1 | h2
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h2))

theorem k_gnb_star_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {S K T q t : Bytes}
    (hs : supiOk S trP) (hk : seafOk S K trP) (hfT : isFresh T = true)
    (hqt : (q = KDF K S ∧ t = KDF q (KDF q (KDF q MAX))) ∨
           (q = KDF (KDF K S) K01 ∧ t = KDF q MAX))
    (hc : ((KDF t T).label trP).IsCorrupt trP.erase) :
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_gNB", KDF t T⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", q⟫))) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K S⟫))) ∨
    ((∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))) ∧
     (supiLabel S).IsCorrupt trP.erase) ∨
    (∃ k, ActionAt trP.erase k (LAction.user (Action.Rev S ⟪pub "NH", t⟫))) ∨
    (∃ C, ueCnAct trP.erase S C ∧ scRev trP.erase C) := by
  rw [show KDF t T = app sig "KDF" [t, T] from rfl, ek, node_label_kdf kdf_role (by decide)] at hc
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_join, Label.isCorrupt_meet] at hc
  rcases hc with hlab | ⟨ht_c, -⟩
  · rcases hlab with ⟨j, X, tag, hj⟩ | ⟨K', S', C, heq, -, -⟩ | ⟨K', S', C, heq, -, -⟩
    · obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hj
      rcases hrev.2.2.2.2.2.2 tag _ rfl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · exact absurd (hrev.2.2.1 _ rfl) (by rw [kdf_not_fresh]; decide)
      · obtain ⟨S', K', hfK', -, hform, -⟩ := hrev.2.2.2.1 _ rfl
        rcases hform with he | he
        · rcases hqt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd (kdf_inj he).1 (fresh_ne_kdf hfK' |>.symm)
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT)
      · obtain ⟨S', K', hfK', -, hform, hmem⟩ := hrev.2.2.2.2.1 _ rfl
        rcases hform with he | ⟨T', -, he⟩ | ⟨T', -, he⟩
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT)
        · obtain ⟨h1, rfl⟩ := kdf_inj he
          rcases hqt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨h1', -⟩ := kdf_inj h1
            obtain ⟨rfl, rfl⟩ := kdf_inj h1'
            exact .inl ⟨j, ri, hri, hmem⟩
          · exact absurd (kdf_inj h1).2 kdf_ne_pub.symm
        · obtain ⟨h1, rfl⟩ := kdf_inj he
          rcases hqt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (kdf_inj h1).2 kdf_ne_pub
          · obtain ⟨h1', -⟩ := kdf_inj h1
            obtain ⟨h2', -⟩ := kdf_inj h1'
            obtain ⟨rfl, rfl⟩ := kdf_inj h2'
            exact .inl ⟨j, ri, hri, hmem⟩
      · obtain ⟨S', K', -, -, hform, -⟩ := hrev.2.2.2.2.2.1 _ rfl
        rcases hform with he | he | he | he
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT)
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT)
        · exact absurd (kdf_inj he).2 (fresh_ne_pub hfT)
        · exact absurd (kdf_inj he).2 (fresh_ne_kdf hfT)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 (fresh_ne_pub hfT)
    · simp only [List.cons.injEq, and_true] at heq
      exact absurd heq.2 (fresh_ne_kdf hfT)
  · rcases hqt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases nh1_corrupt hinv hs hk ht_c with h1 | h2 | h3 | h4
      · exact .inr (.inr (.inr (.inr (.inl h1))))
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inr (.inl h3)))
      · exact .inr (.inr (.inr (.inr (.inr h4))))
    · rcases k_gnb1_corrupt hinv hs hk ht_c with h1 | h2 | h3 | h4 | h5
      · exact .inr (.inr (.inr (.inr (.inl h1))))
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl h3))
      · exact .inr (.inr (.inr (.inl h4)))
      · exact .inr (.inr (.inr (.inr (.inr h5))))

end KeyInv

end «5G_n2_handover»
