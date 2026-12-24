/-
  Design document §14 item 31 (D99): `honnestauthIR` and `honnestauthRI` of
  `examples/sapic/export/LAKE/lake-edhoc.spthy` (EDHOC with signature authentication), on Tamarin's
  translation of the processes (46 rules), with Bob DyLean's methodology, without hypotheses.

  Both lemmas are signature arguments; the Diffie-Hellman exponents are public (no secrecy of the
  session keys is needed):
  * the keys `~skR` (`Honnest(pk(skR), 'Resp')`) and `~skI` (`Honnest(pk(skI), 'Init')`) are secret,
    with the usages `uR` and `uI`; every other value is publishable;
  * the signature predicate (`signPredK`): a responder key signs `<pk(k), th, ad, senc(x,
    hkdfexpand(prk, <th, 'TagK_2m'>))>` only after `DerivedR(pk(k), prk)`; an initiator key signs
    `<pk(k), hash(<th2, c2, rcr>), ad, senc(x, hkdfexpand(prk, <hash(<th2, c2, rcr>), 'TagK_3m'>))>` only
    after `AcceptI(pk(k), pkR, prk, prk)`, where `c2 = senc(<pkR, s, ad2>, K)` is the message 2 that
    told the initiator `pkR` (its states record this from the decryption of `cypher_2`);
  * the checks `if verify(sig, m, pk) = true` are restrictions (`predicate_eq`): the proof runs in the
    transition system restricted to it (D152). After the check, `sig = sign(m, k)` with `pk = pk(k)`;
    `sig` was received, so `k` is publishable or the signature predicate of `k`'s usage holds
    (`SigR`, `SigI`), which `AcceptI` and `AcceptR` record.

  `honnestauthIR`: with `Honnest(pkR, 'Resp')`, `pkR = pk(skR)` for a responder key, secret with the
  usage `uR`, so `DerivedR(pkR, k3)` was logged before `AcceptI`: the MAC inside the signed message
  fixes `k3 = hkdfextract('null', gB^a)`. `honnestauthRI`: with `Honnest(pkI, 'Init')`, the initiator's
  signature covers `hash(<TH_2, cypher_2, 'C_R'>)` and the key of `MAC_3`, so the initiator's
  `cypher_2` is the responder's message 2 (whose plaintext names `pk(skR)`), and its `AcceptI(pkI,
  pk(skR), k4, k4)` came before `AcceptR(pkI, pk(skR), k4)`. Tamarin proves them with the helper
  lemmas `secretR` and `secretI`, which the translation omits (they use `KU`, D15).
-/
import Distribution.examples.sapic.export.LAKE.lake_edhoc.Theory
import Distribution.examples.sapic.export.Shared.SapicBigKit
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted

open DY Tamarin Tamarin.SapicBig
open Tamarin.Notation

namespace edhoc

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the signature predicate -/

/-- The usage of the responders' keys `~skR`. -/
def uR : Usage := { type := "EdhocRespKey", tag := "", data := none }
/-- The usage of the initiators' keys `~skI`. -/
def uI : Usage := { type := "EdhocInitKey", tag := "", data := none }

theorem uR_ne_uI : uR ≠ uI := by simp [uR, uI]

/-- An action is logged in the trace. -/
def Logged (a : Action) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user a)

theorem Logged.later {a : Action} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : Logged a tr1) : Logged a tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- What the responders' keys sign (message 2, after `DerivedR`). -/
def PredR (k m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ th ad x prk, m = ⟪pk(k), th, ad, senc(x, hkdfexpand(prk, ⟪th, pub "TagK_2m"⟫))⟫ ∧
    Logged (Action.DerivedR pk(k) prk) tr

/-- What the initiators' keys sign (message 3, after `AcceptI`, for the `pkR` read from `c2`). -/
def PredI (k m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ th2 c2 rcr ad x prk pkR s ad2 K,
    m = ⟪pk(k), hash(⟪th2, c2, rcr⟫), ad, senc(x, hkdfexpand(prk, ⟪hash(⟪th2, c2, rcr⟫), pub "TagK_3m"⟫))⟫ ∧
    c2 = senc(⟪pkR, s, ad2⟫, K) ∧ Logged (Action.AcceptI pk(k) pkR prk prk) tr

theorem PredR.later {k m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : PredR k m tr1) : PredR k m tr2 :=
  let ⟨a, b, c, d, e, f⟩ := h; ⟨a, b, c, d, e, f.later hle⟩
theorem PredI.later {k m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : PredI k m tr1) : PredI k m tr2 :=
  let ⟨a, b, c, d, e, f, g, h', i, j, k', l, n⟩ := h; ⟨a, b, c, d, e, f, g, h', i, j, k', l, n.later hle⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k u m tr := (u = uR → PredR k m tr.erase) ∧ (u = uI → PredI k m tr.erase)
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    have he := Trace.erase.mono _ _ hle
    exact ⟨fun hu => (h.1 hu).later he, fun hu => (h.2 hu).later he⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A responder key `~skR`: secret, with the usage `uR`. -/
structure KR (k : Bytes) (tr : ProofTrace) : Prop where
  inv : k.Invariant tr
  lab : k.label tr = Label.secret
  use : k.HasUsage uR tr

/-- An initiator key `~skI`: secret, with the usage `uI`. -/
structure KI (k : Bytes) (tr : ProofTrace) : Prop where
  inv : k.Invariant tr
  lab : k.label tr = Label.secret
  use : k.HasUsage uI tr

theorem KR.later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : KR k tr1) : KR k tr2 :=
  let ⟨a, b, c⟩ := lift3 hle ⟨h.1, h.2, h.3⟩; ⟨a, b, c⟩
theorem KI.later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : KI k tr1) : KI k tr2 :=
  let ⟨a, b, c⟩ := lift3 hle ⟨h.1, h.2, h.3⟩; ⟨a, b, c⟩
theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h

theorem KR.ofFresh {k : Bytes} {tr : ProofTrace}
    (h : k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage uR tr) : KR k tr := ⟨h.1, h.2.1, h.2.2⟩
theorem KI.ofFresh {k : Bytes} {tr : ProofTrace}
    (h : k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage uI tr) : KI k tr := ⟨h.1, h.2.1, h.2.2⟩
theorem pub_of_fresh {x : Bytes} {tr : ProofTrace} {u : Usage}
    (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage u tr) : x.Publishable tr :=
  ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem KR.usage {k : Bytes} {tr : ProofTrace} (h : KR k tr) : k.usage tr = uR := by
  rcases h.use with hu | hu
  · exact hu
  · rw [h.lab] at hu; exact (secret_not_pub hu).elim
theorem KI.usage {k : Bytes} {tr : ProofTrace} (h : KI k tr) : k.usage tr = uI := by
  rcases h.use with hu | hu
  · exact hu
  · rw [h.lab] at hu; exact (secret_not_pub hu).elim

/-- The signer of a checked signature under `pkR` (message 2): its key is publishable, or the
    responder predicate gives `DerivedR(pkR, prk)`. -/
def SigR (pkR prk : Bytes) (tr : ProofTrace) : Prop :=
  ∃ k, pkR = node "pk" [k] ∧ k.Invariant tr ∧ (k.Publishable tr ∨ (k.usage tr = uR → Logged (Action.DerivedR pkR prk) tr.erase))

/-- The signer of a checked signature under `pkI` (message 3): its key is publishable, or the
    initiator predicate gives `AcceptI(pkI, pkR, prk, prk)`. -/
def SigI (pkI pkR prk : Bytes) (tr : ProofTrace) : Prop :=
  ∃ k, pkI = node "pk" [k] ∧ k.Invariant tr ∧
    (k.Publishable tr ∨ (k.usage tr = uI → Logged (Action.AcceptI pkI pkR prk prk) tr.erase))

theorem SigR.later {pkR prk : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : SigR pkR prk tr1) :
    SigR pkR prk tr2 := by
  obtain ⟨k, hk, hi, hd⟩ := h
  refine ⟨k, hk, Bytes.Invariant.mono_fast _ _ _ hle hi, ?_⟩
  rcases hd with hp | hu
  · exact .inl (pub_later hle hp)
  · right; intro hu2
    rw [← Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)] at hu2
    exact (hu hu2).later (Trace.erase.mono _ _ hle)

theorem SigI.later {pkI pkR prk : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : SigI pkI pkR prk tr1) :
    SigI pkI pkR prk tr2 := by
  obtain ⟨k, hk, hi, hd⟩ := h
  refine ⟨k, hk, Bytes.Invariant.mono_fast _ _ _ hle hi, ?_⟩
  rcases hd with hp | hu
  · exact .inl (pub_later hle hp)
  · right; intro hu2
    rw [← Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)] at hu2
    exact (hu hu2).later (Trace.erase.mono _ _ hle)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 v_skR_1 => KR v_skR_1 tr
    | .State_111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_1111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_11111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_111111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .Semistate_1111111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_1111111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_11111111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_11111112 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_111111111 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_1111111111 v_a_1 v_skI_1 v_skR_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_11111111111 v_a_1 v_skI_1 v_skR_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_111111111111 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_rC_R_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_rC_R_1.Publishable tr
    | .Let_1111111111111 t0 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_rC_R_1 => t0.Publishable tr ∧ v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ (∃ K, t0 = ⟪v_cypher_2_1, K⟫)
    | .Let_11111111111101 v_x_3 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_rC_R_1 => v_x_3.Publishable tr ∧ v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ (∃ K, v_cypher_2_1 = senc(v_x_3, K))
    | .State_1111111111111 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_plaintext_2_1 v_rC_R_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_plaintext_2_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ (∃ K, v_cypher_2_1 = senc(v_plaintext_2_1, K))
    | .Let_11111111111111 v_plaintext_2_1 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_plaintext_2_1_2 v_rC_R_1 => v_plaintext_2_1.Publishable tr ∧ v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_plaintext_2_1_2.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ v_plaintext_2_1 = v_plaintext_2_1_2 ∧ (∃ K, v_cypher_2_1 = senc(v_plaintext_2_1_2, K))
    | .State_11111111111111 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_pkR_1 v_plaintext_2_1 v_rAD_2_1 v_rC_R_1 v_signed_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_pkR_1.Publishable tr ∧ v_plaintext_2_1.Publishable tr ∧ v_rAD_2_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ v_signed_1.Publishable tr ∧ (∃ K, v_cypher_2_1 = senc(⟪v_pkR_1, v_signed_1, v_rAD_2_1⟫, K))
    | .State_111111111111111 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_pkR_1 v_plaintext_2_1 v_rAD_2_1 v_rC_R_1 v_signed_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_pkR_1.Publishable tr ∧ v_plaintext_2_1.Publishable tr ∧ v_rAD_2_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ v_signed_1.Publishable tr ∧ (∃ K, v_cypher_2_1 = senc(⟪v_pkR_1, v_signed_1, v_rAD_2_1⟫, K)) ∧ SigR v_pkR_1 (hkdfextract(pub "null", v_gB_1 ^ₜ v_a_1)) tr
    | .State_111111111111112 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_pkR_1 v_plaintext_2_1 v_rAD_2_1 v_rC_R_1 v_signed_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_pkR_1.Publishable tr ∧ v_plaintext_2_1.Publishable tr ∧ v_rAD_2_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ v_signed_1.Publishable tr
    | .State_1111111111111111 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_pkR_1 v_plaintext_2_1 v_rAD_2_1 v_rC_R_1 v_signed_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_pkR_1.Publishable tr ∧ v_plaintext_2_1.Publishable tr ∧ v_rAD_2_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ v_signed_1.Publishable tr ∧ (∃ K, v_cypher_2_1 = senc(⟪v_pkR_1, v_signed_1, v_rAD_2_1⟫, K)) ∧ Logged (Action.AcceptI pk(v_skI_1) v_pkR_1 (hkdfextract(pub "null", v_gB_1 ^ₜ v_a_1)) (hkdfextract(pub "null", v_gB_1 ^ₜ v_a_1))) tr.erase
    | .State_11111111111111111 v_a_1 v_skI_1 v_skR_1 v_cypher_2_1 v_gB_1 v_pkR_1 v_plaintext_2_1 v_rAD_2_1 v_rC_R_1 v_signed_1 => v_a_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_2_1.Publishable tr ∧ v_gB_1.Publishable tr ∧ v_pkR_1.Publishable tr ∧ v_plaintext_2_1.Publishable tr ∧ v_rAD_2_1.Publishable tr ∧ v_rC_R_1.Publishable tr ∧ v_signed_1.Publishable tr
    | .State_111111121 v_skI_1 v_skR_1 => KI v_skI_1 tr ∧ KR v_skR_1 tr
    | .State_1111111211 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_11111112111 v_b_1 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_111111121111 v_b_1 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_111111121112 v_b_1 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211111 v_b_1 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211121 v_b_1 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr ∧ Logged (Action.DerivedR pk(v_skR_1) (hkdfextract(pub "null", v_gA_2 ^ₜ v_b_1))) tr.erase
    | .State_11111112111211 v_b_1 v_skI_1 v_skR_1 v_mcorr_1 v_rAD_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr ∧ Logged (Action.DerivedR pk(v_skR_1) (hkdfextract(pub "null", v_gA_2 ^ₜ v_b_1))) tr.erase
    | .State_111111121112111 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr ∧ Logged (Action.DerivedR pk(v_skR_1) (hkdfextract(pub "null", v_gA_2 ^ₜ v_b_1))) tr.erase
    | .Let_1111111211121111 t0 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_gA_2 => t0.Publishable tr ∧ v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_11111112111211101 v_x_3 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_gA_2 => v_x_3.Publishable tr ∧ v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211121111 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_plaintext_3_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_plaintext_3_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .Let_11111112111211111 v_plaintext_3_1 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_plaintext_3_1_2 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_gA_2 => v_plaintext_3_1.Publishable tr ∧ v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_plaintext_3_1_2.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_11111112111211111 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_pkI_1 v_plaintext_3_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_Signed3_2 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_pkI_1.Publishable tr ∧ v_plaintext_3_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_Signed3_2.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_111111121112111111 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_pkI_1 v_plaintext_3_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_Signed3_2 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_pkI_1.Publishable tr ∧ v_plaintext_3_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_Signed3_2.Publishable tr ∧ v_gA_2.Publishable tr ∧ SigI v_pkI_1 (pk(v_skR_1)) (hkdfextract(pub "null", v_gA_2 ^ₜ v_b_1)) tr
    | .State_111111121112111112 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_pkI_1 v_plaintext_3_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_Signed3_2 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_pkI_1.Publishable tr ∧ v_plaintext_3_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_Signed3_2.Publishable tr ∧ v_gA_2.Publishable tr
    | .State_1111111211121111111 v_b_1 v_skI_1 v_skR_1 v_cypher_3_1 v_mcorr_1 v_pkI_1 v_plaintext_3_1 v_rAD_1 v_rAD_3_1 v_rC_I_1 v_Signed3_2 v_gA_2 => v_b_1.Publishable tr ∧ KI v_skI_1 tr ∧ KR v_skR_1 tr ∧ v_cypher_3_1.Publishable tr ∧ v_mcorr_1.Publishable tr ∧ v_pkI_1.Publishable tr ∧ v_plaintext_3_1.Publishable tr ∧ v_rAD_1.Publishable tr ∧ v_rAD_3_1.Publishable tr ∧ v_rC_I_1.Publishable tr ∧ v_Signed3_2.Publishable tr ∧ v_gA_2.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f <;> split_hyps <;> split_conj <;>
      first
      | exact pub_later hle (by with_reducible assumption)
      | exact KR.later hle (by with_reducible assumption)
      | exact KI.later hle (by with_reducible assumption)
      | exact Logged.later he (by with_reducible assumption)
      | exact SigR.later hle (by with_reducible assumption)
      | exact SigI.later hle (by with_reducible assumption)
      | with_reducible assumption
      | exact ⟨_, (by with_reducible assumption)⟩

/-- `Honnest(p, t)`: `p` is the public key of a responder key (`t = 'Resp'`) or of an initiator key
    (`t = 'Init'`). `AcceptI(pkI, pkR, k3, k4)`: the check of `pkR`'s signature (`SigR`); `AcceptR(pkI,
    pkR, k4)`: the check of `pkI`'s signature (`SigI`). -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Honnest p t => (t = pub "Resp" → ∃ k, p = node "pk" [k] ∧ KR k tr) ∧ (t = pub "Init" → ∃ k, p = node "pk" [k] ∧ KI k tr)
    | .AcceptI _ pkR k3 _ => SigR pkR k3 tr
    | .AcceptR pkI pkR k4 => SigI pkI pkR k4 tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

#tamarin_rule_kit

/-! ## Messages -/

/-- What the attacker decrypts: the message of a publishable `<senc(x, k), k>`. -/
theorem sdec_pub {x k : Bytes} {tr : ProofTrace} (h : (⟪senc(x, k), k⟫).Publishable tr) : x.Publishable tr := by
  have hs := tuple_args_publishable sig_known rfl h (by simp) (senc(x, k)) (by simp)
  rw [Sym.senc] at hs
  obtain ⟨hxi, hk⟩ := senc_inv hs
  rcases hk with ⟨-, hf⟩ | ⟨hx, -⟩
  · exact hf.elim
  · exact hx

theorem tuple3_pub {a b c : Bytes} {tr : ProofTrace} (h : (⟪a, b, c⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
   tuple_args_publishable sig_known rfl h (by simp) b (by simp),
   tuple_args_publishable sig_known rfl h (by simp) c (by simp)⟩

theorem tuple2_pub {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
   tuple_args_publishable sig_known rfl h (by simp) b (by simp)⟩

theorem tuple4_pub {a b c d : Bytes} {tr : ProofTrace} (h : (⟪a, b, c, d⟫).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr ∧ d.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
   tuple_args_publishable sig_known rfl h (by simp) b (by simp),
   tuple_args_publishable sig_known rfl h (by simp) c (by simp),
   tuple_args_publishable sig_known rfl h (by simp) d (by simp)⟩

theorem tuple2_inj {a b a' b' : Bytes} (h : ⟪a, b⟫ = ⟪a', b'⟫) : a = a' ∧ b = b' := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple3_inj {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) : a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- A public key is publishable. -/
theorem pkPub {k : Bytes} {tr : ProofTrace} (h : k.Invariant tr) : (pk(k)).Publishable tr := by
  rw [Sym.pk]; exact pk_publishable h

/-- `app_publishable` with the default public powers. -/
theorem appPub {f : String} {args : List Bytes} {tr : ProofTrace} (hpriv : f ∈ reserved ∨ AppRoles.priv f = false)
    (h : ∀ a ∈ args, a.Publishable tr) : (app sig f args).Publishable tr :=
  app_publishable sig_known f args h hpriv (Or.inr (dhDropAt_default (fun _ => rfl) tr))

/-! ## The restricted transition system -/

/-- The steps keep the restriction `predicate_eq`. -/
abbrev P : ExecTrace → Prop := predicate_eq

theorem P_closed : PrefixClosed P := fun _ _ hle h i a b hi => h i a b (actionAt_later hle hi)

/-- A check `verify(s, m, p) = true` that passed: `s = sign(m, k)` and `p = pk(k)`. -/
theorem verify_true {s m p : Bytes} (h : verify(s, m, p) = true()) : ∃ k, s = node "sign" [m, k] ∧ p = node "pk" [k] := by
  rcases app_verify sig_known rfl s m p with ⟨k, hs, hp, -⟩ | hn
  · exact ⟨k, hs, hp⟩
  · rw [hn, Sym.true] at h; exact absurd (node_inj h).1 (by decide)

/-! ## The rules keep the invariant -/

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

set_option hygiene false in
/-- A publishable message, built from publishable values, keys under `pk`, public names, and the
    honest signatures whose action is logged. -/
syntax "pubt" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pubt) => `(tactic| first
      | with_reducible assumption
      | (guard_arg_head Tamarin.pub; exact pub_publishable _ _)
      | (guard_arg_head Tamarin.tuple
         refine tuple_pub (by simp) ?_
         simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         split_conj <;> pubt)
      | (guard_arg_head Tamarin.app
         first
         | (guard_app_sym "sign"
            first
            | (with_reducible refine signR_pub ?_ ?_ ?_
               · with_reducible assumption
               · with_reducible assumption
               · pubt)
            | (with_reducible apply signI_pub
               · with_reducible assumption
               · with_reducible assumption
               · with_reducible assumption
               · pubt))
         | (guard_app_sym "pk"
            first
            | exact pkPub (KR.inv (by with_reducible assumption))
            | exact pkPub (KI.inv (by with_reducible assumption)))
         | (refine appPub ?_ ?_
            · first | exact Or.inl (by decide) | exact Or.inr rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              split_conj <;> pubt)))

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace before the step. -/
syntax "atom_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| atom_tac) => `(tactic| first
      | with_reducible assumption
      | exact pub_of_fresh hf0
      | exact KR.ofFresh hf0
      | exact KI.ofFresh hf0
      | exact sdec_pub (by with_reducible assumption)
      | exact (tuple3_pub (by with_reducible assumption)).1
      | exact (tuple3_pub (by with_reducible assumption)).2.1
      | exact (tuple3_pub (by with_reducible assumption)).2.2
      | exact (tuple2_pub (by with_reducible assumption)).1
      | exact (tuple2_pub (by with_reducible assumption)).2
      | exact (tuple4_pub (by with_reducible assumption)).1
      | exact (tuple4_pub (by with_reducible assumption)).2.1
      | exact (tuple4_pub (by with_reducible assumption)).2.2.1
      | exact (tuple4_pub (by with_reducible assumption)).2.2.2
      | pubt)

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace `tr'` after the step: from the trace before,
    or the step's own action. -/
macro "conc_atom " r:ident : tactic => `(tactic| first
  | with_reducible assumption
  | rfl
  | exact ⟨_, rfl⟩
  | exact ⟨_, (by with_reducible assumption)⟩
  | exact ⟨_, (tuple2_inj (by with_reducible assumption)).1.symm⟩
  | exact SigR.later hle (by with_reducible assumption)
  | exact SigI.later hle (by with_reducible assumption)
  | exact pub_later hle (by atom_tac)
  | exact KR.later hle (by atom_tac)
  | exact KI.later hle (by atom_tac)
  | exact Logged.later (Trace.erase.mono _ _ hle) (by with_reducible assumption)
  | exact ⟨_, Logged.later (Trace.erase.mono _ _ hle) (by with_reducible assumption)⟩
  | exact ⟨_, actionAt_of_loggedAt hlog (by simp [$r:ident]; done)⟩)

set_option hygiene false in
/-- The premises of a rule obligation (`RuleInvR`), split into their atoms. -/
macro "sapic_pre " r:ident : tactic => `(tactic| (
  intro σ hs fr tr hwf hinv hfr hpos hlen hprems hst hex
  simp only [$r:ident, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const,
    implies_true, and_true, Prem.fact, stateInv_user, stateInv_In] at hprems
  split_hyps
  try (have hf0 := hfr 0 (by decide))))

set_option hygiene false in
/-- The rest of a rule obligation after `sapic_pre`: the event invariant follows from the premises,
    and the conclusions and outputs are built from the premises' atoms and the step's actions. -/
macro "sapic_post " r:ident : tactic => `(tactic| (
  refine ⟨?_, fun tr' hle hinv' hlog hP => ⟨?_, ?_⟩⟩
  · simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv] <;>
      first | with_reducible assumption | exact ⟨_, (by with_reducible assumption)⟩
  · rule_concs $r
    all_goals (split_conj; all_goals conc_atom $r)
  · intro m hm
    simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false] at hm
    all_goals (subst hm; exact pub_later hle (by pubt))))

set_option hygiene false in
/-- A rule obligation whose event invariant follows from the premises, and whose conclusions and
    outputs are built from the premises' atoms and the step's actions. -/
macro "sapic_rule " r:ident : tactic => `(tactic| (sapic_pre $r; sapic_post $r))

/-- **R signs message 2** after its `DerivedR`. -/
theorem signR_pub {k th ad x prk : Bytes} {tr : ProofTrace} (hk : KR k tr)
    (hl : Logged (Action.DerivedR pk(k) prk) tr.erase)
    (hm : (⟪pk(k), th, ad, senc(x, hkdfexpand(prk, ⟪th, pub "TagK_2m"⟫))⟫).Publishable tr) :
    (sign(⟪pk(k), th, ad, senc(x, hkdfexpand(prk, ⟪th, pub "TagK_2m"⟫))⟫, k)).Publishable tr := by
  rw [Sym.sign]
  exact sign_publishable hm.1 hk.inv
    (.inl ⟨fun _ => ⟨th, ad, x, prk, rfl, hl⟩, fun hu => absurd (hk.usage.symm.trans hu) uR_ne_uI⟩)

/-- **I signs message 3** after its `AcceptI`, for the `pkR` of its message 2 `c2`. -/
theorem signI_pub {k th2 c2 rcr ad x prk pkR s ad2 K : Bytes} {tr : ProofTrace} (hk : KI k tr)
    (hc : c2 = senc(⟪pkR, s, ad2⟫, K))
    (hl : Logged (Action.AcceptI pk(k) pkR prk prk) tr.erase)
    (hm : (⟪pk(k), hash(⟪th2, c2, rcr⟫), ad, senc(x, hkdfexpand(prk, ⟪hash(⟪th2, c2, rcr⟫), pub "TagK_3m"⟫))⟫).Publishable tr) :
    (sign(⟪pk(k), hash(⟪th2, c2, rcr⟫), ad, senc(x, hkdfexpand(prk, ⟪hash(⟪th2, c2, rcr⟫), pub "TagK_3m"⟫))⟫, k)).Publishable tr := by
  rw [Sym.sign]
  exact sign_publishable hm.1 hk.inv
    (.inl ⟨fun hu => absurd (hk.usage.symm.trans hu) (Ne.symm uR_ne_uI),
      fun _ => ⟨th2, c2, rcr, ad, x, prk, pkR, s, ad2, K, rfl, hc, hl⟩⟩)

/-- A publishable signature, read with the signature predicate. -/
theorem sig_of_pub {m k : Bytes} {tr : ProofTrace} (hs : (node "sign" [m, k]).Publishable tr) :
    k.Invariant tr ∧ (k.Publishable tr ∨
      ((k.usage tr = uR → PredR k m tr.erase) ∧ (k.usage tr = uI → PredI k m tr.erase))) := by
  have hi := ((node_Invariant "sign" [m, k] tr).1 hs.1).1 k (by simp)
  rcases sign_inv hs with hp | hp
  · exact ⟨hi, .inr hp⟩
  · exact ⟨hi, .inl hp⟩

/-- `Honnest(pk(skR), 'Resp')`. -/
theorem eventHonnestpkskRskeyResp_0_1111_ok : RuleInvR P eventHonnestpkskRskeyResp_0_1111 (LR _) := ⟨by
  sapic_pre eventHonnestpkskRskeyResp_0_1111
  refine ⟨?_, fun tr' hle hinv' hlog hP => ⟨?_, by simp [eventHonnestpkskRskeyResp_0_1111]⟩⟩
  · rw [Tamarin.eventInv_mkInstance]
    intro a ha
    simp only [eventHonnestpkskRskeyResp_0_1111, List.mem_singleton] at ha
    subst ha
    exact ⟨fun _ => ⟨_, Sym.pk _, ‹KR σ.«skR.1» tr›⟩, fun h => absurd h (pub_ne (by decide))⟩
  · rule_concs eventHonnestpkskRskeyResp_0_1111
    all_goals (split_conj; all_goals conc_atom eventHonnestpkskRskeyResp_0_1111)⟩

/-- `Honnest(pk(skI), 'Init')`. -/
theorem eventHonnestpkskIskeyInit_0_11111_ok : RuleInvR P eventHonnestpkskIskeyInit_0_11111 (LR _) := ⟨by
  sapic_pre eventHonnestpkskIskeyInit_0_11111
  refine ⟨?_, fun tr' hle hinv' hlog hP => ⟨?_, by simp [eventHonnestpkskIskeyInit_0_11111]⟩⟩
  · rw [Tamarin.eventInv_mkInstance]
    intro a ha
    simp only [eventHonnestpkskIskeyInit_0_11111, List.mem_singleton] at ha
    subst ha
    exact ⟨fun h => absurd h (pub_ne (by decide)), fun _ => ⟨_, Sym.pk _, ‹KI σ.«skI.1» tr›⟩⟩
  · rule_concs eventHonnestpkskIskeyInit_0_11111
    all_goals (split_conj; all_goals conc_atom eventHonnestpkskIskeyInit_0_11111)⟩

/-- I decrypts message 2: `cypher_2 = senc(<pkR, signed, rAD_2>, K)`. -/
theorem letpkRsignedrADplaintext_1_1111111111111_ok : RuleInvR P letpkRsignedrADplaintext_1_1111111111111 (LR _) := ⟨by
  sapic_pre letpkRsignedrADplaintext_1_1111111111111
  obtain ⟨K, hc⟩ : ∃ K, σ.«cypher_2.1» = senc(σ.«plaintext_2.1», K) := ⟨_, by with_reducible assumption⟩
  have hpt : ⟪σ.«pkR.1», σ.«signed.1», σ.«rAD_2.1»⟫ = σ.«plaintext_2.1» := by with_reducible assumption
  rw [← hpt] at hc
  refine ⟨by simp [Tamarin.eventInv_mkInstance, letpkRsignedrADplaintext_1_1111111111111, Tamarin.ActInv.inv], fun tr' hle hinv' hlog hP => ⟨?_, by simp [letpkRsignedrADplaintext_1_1111111111111]⟩⟩
  rule_concs letpkRsignedrADplaintext_1_1111111111111
  split_conj
  all_goals first
    | exact ⟨K, hc⟩
    | conc_atom letpkRsignedrADplaintext_1_1111111111111⟩

/-- **I checks R's signature** (`predicate_eq`): the signed `MAC_2` names `hkdfextract('null', gB^a)`,
    so the signer's key is publishable or `DerivedR(pkR, hkdfextract('null', gB^a))` was logged. -/
theorem ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111_ok : RuleInvR P ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111 (LR _) := ⟨by
  sapic_pre ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111
  refine ⟨by simp [Tamarin.eventInv_mkInstance, ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111, Tamarin.ActInv.inv],
    fun tr' hle hinv' hlog hP => ⟨?_, by simp [ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111]⟩⟩
  have he := hP _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, hs, hp⟩ := verify_true he
  have hsp := hs ▸ ‹σ.«signed.1».Publishable tr›
  obtain ⟨hki, hd⟩ := sig_of_pub hsp
  have hsig : SigR σ.«pkR.1» (hkdfextract(pub "null", σ.«gB.1» ^ₜ σ.«a.1»)) tr := by
    refine ⟨k, hp, hki, ?_⟩
    rcases hd with hpub | ⟨hR, -⟩
    · exact .inl hpub
    · right; intro hu
      obtain ⟨th, ad, x, prk, hm, hl⟩ := hR hu
      obtain ⟨-, -, -, h4⟩ := tuple4_inj hm
      rw [Sym.senc, Sym.senc] at h4
      have h5 := (node_inj h4).2
      simp only [List.cons.injEq, and_true] at h5
      have h6 := Sym.inj_hkdfexpand h5.2
      simp only [List.cons.injEq, and_true] at h6
      rw [h6.1, hp, ← Sym.pk]
      exact hl
  rule_concs ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111
  split_conj
  all_goals first
    | exact SigR.later hle hsig
    | conc_atom ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111⟩

/-- **R checks I's signature** (`predicate_eq`): the signed `TH_3` names R's message 2, whose plaintext
    names `pk(skR)`, and `MAC_3` names `hkdfextract('null', gA^b)`, so the signer's key is publishable or
    `AcceptI(pkI, pk(skR), prk, prk)` was logged. -/
theorem ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111_ok : RuleInvR P ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111 (LR _) := ⟨by
  sapic_pre ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111
  refine ⟨by simp [Tamarin.eventInv_mkInstance, ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111, Tamarin.ActInv.inv],
    fun tr' hle hinv' hlog hP => ⟨?_, by simp [ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111]⟩⟩
  have he := hP _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, hs, hp⟩ := verify_true he
  have hsp := hs ▸ ‹σ.«Signed3.2».Publishable tr›
  obtain ⟨hki, hd⟩ := sig_of_pub hsp
  have hsig : SigI σ.«pkI.1» (pk(σ.«skR.1»)) (hkdfextract(pub "null", σ.«gA.2» ^ₜ σ.«b.1»)) tr := by
    refine ⟨k, hp, hki, ?_⟩
    rcases hd with hpub | ⟨-, hI⟩
    · exact .inl hpub
    · right; intro hu
      obtain ⟨th2, c2, rcr, ad, x, prk, pkR, s, ad2, K, hm, hc, hl⟩ := hI hu
      obtain ⟨-, h2, -, h4⟩ := tuple4_inj hm
      have h2' := Sym.inj_hash h2
      simp only [List.cons.injEq, and_true] at h2'
      obtain ⟨-, hc2, -⟩ := tuple3_inj h2'
      rw [hc, Sym.senc, Sym.senc] at hc2
      have h7 := (node_inj hc2).2
      simp only [List.cons.injEq, and_true] at h7
      obtain ⟨hpk, -, -⟩ := tuple3_inj h7.1
      rw [Sym.senc, Sym.senc] at h4
      have h5 := (node_inj h4).2
      simp only [List.cons.injEq, and_true] at h5
      have h6 := Sym.inj_hkdfexpand h5.2
      simp only [List.cons.injEq, and_true] at h6
      rw [h6.1, hp, ← Sym.pk, hpk]
      exact hl
  rule_concs ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111
  split_conj
  all_goals first
    | exact SigI.later hle hsig
    | conc_atom ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111⟩

theorem Init_ok : RuleInvR P Init (LR _) := ⟨by sapic_rule Init⟩
theorem p_0__ok : RuleInvR P p_0_ (LR _) := ⟨by sapic_rule p_0_⟩
theorem p_1__ok : RuleInvR P p_1_ (LR _) := ⟨by sapic_rule p_1_⟩
theorem newskRskey_0_1_ok : RuleInvR P newskRskey_0_1 (fun _ _ => (fun _ => Label.secret, fun _ => uR)) := ⟨by sapic_rule newskRskey_0_1⟩
theorem newskIskey_0_11_ok : RuleInvR P newskIskey_0_11 (fun _ _ => (fun _ => Label.secret, fun _ => uI)) := ⟨by sapic_rule newskIskey_0_11⟩
theorem outpkskRskeypkskIskey_0_111_ok : RuleInvR P outpkskRskeypkskIskey_0_111 (LR _) := ⟨by sapic_rule outpkskRskeypkskIskey_0_111⟩
theorem p_0_111111_ok : RuleInvR P p_0_111111 (LR _) := ⟨by sapic_rule p_0_111111⟩
theorem p_1_111111_ok : RuleInvR P p_1_111111 (LR _) := ⟨by sapic_rule p_1_111111⟩
theorem p_0_1111111_ok : RuleInvR P p_0_1111111 (LR _) := ⟨by sapic_rule p_0_1111111⟩
theorem IskIskey_0_11111111_ok : RuleInvR P IskIskey_0_11111111 (LR _) := ⟨by sapic_rule IskIskey_0_11111111⟩
theorem newa_0_111111111_ok : RuleInvR P newa_0_111111111 (LR _) := ⟨by sapic_rule newa_0_111111111⟩
theorem outmgaCIAD_0_1111111111_ok : RuleInvR P outmgaCIAD_0_1111111111 (LR _) := ⟨by sapic_rule outmgaCIAD_0_1111111111⟩
theorem inCIgBrCRcypher_0_11111111111_ok : RuleInvR P inCIgBrCRcypher_0_11111111111 (LR _) := ⟨by sapic_rule inCIgBrCRcypher_0_11111111111⟩
theorem letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_0_111111111111_ok : RuleInvR P letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_0_111111111111 (LR _) := ⟨by sapic_rule letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_0_111111111111⟩
theorem letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_1_111111111111_ok : RuleInvR P letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_1_111111111111 (LR _) := ⟨by sapic_rule letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_1_111111111111⟩
theorem letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_2_111111111111_ok : RuleInvR P letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_2_111111111111 (LR _) := ⟨by sapic_rule letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_2_111111111111⟩
theorem letpkRsignedrADplaintext_0_1111111111111_ok : RuleInvR P letpkRsignedrADplaintext_0_1111111111111 (LR _) := ⟨by sapic_rule letpkRsignedrADplaintext_0_1111111111111⟩
theorem ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_1_11111111111111_ok : RuleInvR P ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_1_11111111111111 (LR _) := ⟨by sapic_rule ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_1_11111111111111⟩
theorem eventAcceptIpkskIskeypkRhkdfextractnullgBahkdfextractnullgBa_0_111111111111111_ok : RuleInvR P eventAcceptIpkskIskeypkRhkdfextractnullgBahkdfextractnullgBa_0_111111111111111 (LR _) := ⟨by sapic_rule eventAcceptIpkskIskeypkRhkdfextractnullgBahkdfextractnullgBa_0_111111111111111⟩
theorem outrCRsencpkskIskeysignpkskIskeyhashhashmgaCIADCIgBrCRcypherrCRADsenchashhashmgaCIADCIgBrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKaeAD_0_1111111111111111_ok : RuleInvR P outrCRsencpkskIskeysignpkskIskeyhashhashmgaCIADCIgBrCRcypherrCRADsenchashhashmgaCIADCIgBrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKaeAD_0_1111111111111111 (LR _) := ⟨by sapic_rule outrCRsencpkskIskeysignpkskIskeyhashhashmgaCIADCIgBrCRcypherrCRADsenchashhashmgaCIADCIgBrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKaeAD_0_1111111111111111⟩
theorem p_0_11111111111111111_ok : RuleInvR P p_0_11111111111111111 (LR _) := ⟨by sapic_rule p_0_11111111111111111⟩
theorem p_0_111111111111112_ok : RuleInvR P p_0_111111111111112 (LR _) := ⟨by sapic_rule p_0_111111111111112⟩
theorem RskRskey_0_11111112_ok : RuleInvR P RskRskey_0_11111112 (LR _) := ⟨by sapic_rule RskRskey_0_11111112⟩
theorem inmcorrgArCIrAD_0_111111121_ok : RuleInvR P inmcorrgArCIrAD_0_111111121 (LR _) := ⟨by sapic_rule inmcorrgArCIrAD_0_111111121⟩
theorem newb_0_1111111211_ok : RuleInvR P newb_0_1111111211 (LR _) := ⟨by sapic_rule newb_0_1111111211⟩
theorem ifmcorrm_0_11111112111_ok : RuleInvR P ifmcorrm_0_11111112111 (LR _) := ⟨by sapic_rule ifmcorrm_0_11111112111⟩
theorem ifmcorrm_1_11111112111_ok : RuleInvR P ifmcorrm_1_11111112111 (LR _) := ⟨by sapic_rule ifmcorrm_1_11111112111⟩
theorem outnotimplementedyet_0_111111121111_ok : RuleInvR P outnotimplementedyet_0_111111121111 (LR _) := ⟨by sapic_rule outnotimplementedyet_0_111111121111⟩
theorem p_0_1111111211111_ok : RuleInvR P p_0_1111111211111 (LR _) := ⟨by sapic_rule p_0_1111111211111⟩
theorem eventDerivedRpkskRskeyhkdfextractnullgAb_0_111111121112_ok : RuleInvR P eventDerivedRpkskRskeyhkdfextractnullgAb_0_111111121112 (LR _) := ⟨by sapic_rule eventDerivedRpkskRskeyhkdfextractnullgAb_0_111111121112⟩
theorem outrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKe_0_1111111211121_ok : RuleInvR P outrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKe_0_1111111211121 (LR _) := ⟨by sapic_rule outrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKe_0_1111111211121⟩
theorem inCRcypherrAD_0_11111112111211_ok : RuleInvR P inCRcypherrAD_0_11111112111211 (LR _) := ⟨by sapic_rule inCRcypherrAD_0_11111112111211⟩
theorem letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_0_111111121112111_ok : RuleInvR P letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_0_111111121112111 (LR _) := ⟨by sapic_rule letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_0_111111121112111⟩
theorem letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_1_111111121112111_ok : RuleInvR P letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_1_111111121112111 (LR _) := ⟨by sapic_rule letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_1_111111121112111⟩
theorem letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_2_111111121112111_ok : RuleInvR P letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_2_111111121112111 (LR _) := ⟨by sapic_rule letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_2_111111121112111⟩
theorem letpkISignedrADplaintext_0_1111111211121111_ok : RuleInvR P letpkISignedrADplaintext_0_1111111211121111 (LR _) := ⟨by sapic_rule letpkISignedrADplaintext_0_1111111211121111⟩
theorem letpkISignedrADplaintext_1_1111111211121111_ok : RuleInvR P letpkISignedrADplaintext_1_1111111211121111 (LR _) := ⟨by sapic_rule letpkISignedrADplaintext_1_1111111211121111⟩
theorem ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_1_11111112111211111_ok : RuleInvR P ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_1_11111112111211111 (LR _) := ⟨by sapic_rule ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_1_11111112111211111⟩
theorem eventAcceptRpkIpkskRskeyhkdfextractnullgAb_0_111111121112111111_ok : RuleInvR P eventAcceptRpkIpkskRskeyhkdfextractnullgAb_0_111111121112111111 (LR _) := ⟨by sapic_rule eventAcceptRpkIpkskRskeyhkdfextractnullgAb_0_111111121112111111⟩
theorem p_0_1111111211121111111_ok : RuleInvR P p_0_1111111211121111111 (LR _) := ⟨by sapic_rule p_0_1111111211121111111⟩
theorem p_0_111111121112111112_ok : RuleInvR P p_0_111111121112111112 (LR _) := ⟨by sapic_rule p_0_111111121112111112⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Init_ok⟩
  · exact ⟨_, p_0__ok⟩
  · exact ⟨_, p_1__ok⟩
  · exact ⟨_, newskRskey_0_1_ok⟩
  · exact ⟨_, newskIskey_0_11_ok⟩
  · exact ⟨_, outpkskRskeypkskIskey_0_111_ok⟩
  · exact ⟨_, eventHonnestpkskRskeyResp_0_1111_ok⟩
  · exact ⟨_, eventHonnestpkskIskeyInit_0_11111_ok⟩
  · exact ⟨_, p_0_111111_ok⟩
  · exact ⟨_, p_1_111111_ok⟩
  · exact ⟨_, p_0_1111111_ok⟩
  · exact ⟨_, IskIskey_0_11111111_ok⟩
  · exact ⟨_, newa_0_111111111_ok⟩
  · exact ⟨_, outmgaCIAD_0_1111111111_ok⟩
  · exact ⟨_, inCIgBrCRcypher_0_11111111111_ok⟩
  · exact ⟨_, letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_0_111111111111_ok⟩
  · exact ⟨_, letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_1_111111111111_ok⟩
  · exact ⟨_, letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_2_111111111111_ok⟩
  · exact ⟨_, letpkRsignedrADplaintext_0_1111111111111_ok⟩
  · exact ⟨_, letpkRsignedrADplaintext_1_1111111111111_ok⟩
  · exact ⟨_, ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111_ok⟩
  · exact ⟨_, ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_1_11111111111111_ok⟩
  · exact ⟨_, eventAcceptIpkskIskeypkRhkdfextractnullgBahkdfextractnullgBa_0_111111111111111_ok⟩
  · exact ⟨_, outrCRsencpkskIskeysignpkskIskeyhashhashmgaCIADCIgBrCRcypherrCRADsenchashhashmgaCIADCIgBrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKaeAD_0_1111111111111111_ok⟩
  · exact ⟨_, p_0_11111111111111111_ok⟩
  · exact ⟨_, p_0_111111111111112_ok⟩
  · exact ⟨_, RskRskey_0_11111112_ok⟩
  · exact ⟨_, inmcorrgArCIrAD_0_111111121_ok⟩
  · exact ⟨_, newb_0_1111111211_ok⟩
  · exact ⟨_, ifmcorrm_0_11111112111_ok⟩
  · exact ⟨_, ifmcorrm_1_11111112111_ok⟩
  · exact ⟨_, outnotimplementedyet_0_111111121111_ok⟩
  · exact ⟨_, p_0_1111111211111_ok⟩
  · exact ⟨_, eventDerivedRpkskRskeyhkdfextractnullgAb_0_111111121112_ok⟩
  · exact ⟨_, outrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKe_0_1111111211121_ok⟩
  · exact ⟨_, inCRcypherrAD_0_11111112111211_ok⟩
  · exact ⟨_, letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_0_111111121112111_ok⟩
  · exact ⟨_, letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_1_111111121112111_ok⟩
  · exact ⟨_, letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_2_111111121112111_ok⟩
  · exact ⟨_, letpkISignedrADplaintext_0_1111111211121111_ok⟩
  · exact ⟨_, letpkISignedrADplaintext_1_1111111211121111_ok⟩
  · exact ⟨_, ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111_ok⟩
  · exact ⟨_, ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_1_11111112111211111_ok⟩
  · exact ⟨_, eventAcceptRpkIpkskRskeyhkdfextractnullgAb_0_111111121112111111_ok⟩
  · exact ⟨_, p_0_1111111211121111111_ok⟩
  · exact ⟨_, p_0_111111121112111112_ok⟩

/-! ## The lemmas -/

/-- An action whose invariant names an action logged before it. -/
theorem logged_before {trP : ProofTrace} {i : Nat} {a : Action} (h : Logged a (trP.prefix i).erase) :
    ∃ j, j < i ∧ ActionAt trP.erase j (LAction.user a) := by
  obtain ⟨j, hj⟩ := h
  rw [Trace.erase_prefix] at hj
  obtain ⟨hji, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hji, hj'⟩

/-- A key with a label and usage at one prefix has them at every prefix where it is well-formed. -/
theorem key_at {trP : ProofTrace} {k : Bytes} {i l : Nat} {u : Usage} (hi : k.Invariant (trP.prefix i))
    (hl : k.Invariant (trP.prefix l)) (hlab : k.label (trP.prefix l) = Label.secret) (hu : k.usage (trP.prefix l) = u) :
    k.label (trP.prefix i) = Label.secret ∧ k.usage (trP.prefix i) = u := by
  have wi := Bytes.wellFormed_of_invariant _ _ hi
  have wl := Bytes.wellFormed_of_invariant _ _ hl
  refine ⟨by rw [label_trP wi, ← label_trP wl, hlab], ?_⟩
  rw [Bytes.usage.mono _ _ _ (Trace.prefix_le trP i) wi, ← Bytes.usage.mono _ _ _ (Trace.prefix_le trP l) wl, hu]

theorem not_pub_secret {k : Bytes} {tr : ProofTrace} (h : k.label tr = Label.secret) : ¬ k.Publishable tr := fun hp => by
  have := hp.2; rw [h] at this; exact secret_not_pub this

/-- **`honnestauthIR`**: `AcceptI(pkI, pkR, k3, k4)` records the check of `pkR`'s signature; with
    `Honnest(pkR, 'Resp')`, the signer's key is a responder key (secret, usage `uR`), so
    `DerivedR(pkR, k3)` was logged before. -/
theorem honnestauthIR_proof : honnestauthIR := by
  rintro tr h _ ⟨hpeq, -⟩ pkI pkR k3 k4 i l ⟨hA, hH⟩
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hpeq
  obtain ⟨-, -, -, k, hk, hki, hd⟩ := act_inv hinv hA
  obtain ⟨-, -, -, hR, -⟩ := act_inv hinv hH
  obtain ⟨k', hk', hKR⟩ := hR rfl
  rw [hk] at hk'
  have hkk : k = k' := by simpa using (node_inj hk').2
  subst hkk
  obtain ⟨hlab, hus⟩ := key_at hki hKR.inv hKR.lab hKR.usage
  rcases hd with hp | hu
  · exact absurd hp (not_pub_secret hlab)
  · exact logged_before (hu hus)

/-- **`honnestauthRI`**: `AcceptR(pkI, pkR, k4)` records the check of `pkI`'s signature; with
    `Honnest(pkI, 'Init')`, the signer's key is an initiator key (secret, usage `uI`), so
    `AcceptI(pkI, pkR, k4, k4)` was logged before. -/
theorem honnestauthRI_proof : honnestauthRI := by
  rintro tr h _ ⟨hpeq, -⟩ pkI pkR k4 i l ⟨hA, hH⟩
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hpeq
  obtain ⟨-, -, -, k, hk, hki, hd⟩ := act_inv hinv hA
  obtain ⟨-, -, -, -, hI⟩ := act_inv hinv hH
  obtain ⟨k', hk', hKI⟩ := hI rfl
  rw [hk] at hk'
  have hkk : k = k' := by simpa using (node_inj hk').2
  subst hkk
  obtain ⟨hlab, hus⟩ := key_at hki hKI.inv hKI.lab hKI.usage
  rcases hd with hp | hu
  · exact absurd hp (not_pub_secret hlab)
  · obtain ⟨j, hj, hj'⟩ := logged_before (hu hus)
    exact ⟨j, k4, hj, hj'⟩

end edhoc
