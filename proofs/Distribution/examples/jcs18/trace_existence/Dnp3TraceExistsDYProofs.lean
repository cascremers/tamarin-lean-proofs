/-
  Design document §16 (D70, D88): `update_key_secrecy`, `update_key_sourced`, `update_key_agreement`,
  `session_key_secrecy`, `sessionkeys_sourced` and `skiup_agreement` of
  `examples/jcs18/trace-existence.spthy`, proven with Bob DyLean's methodology, without hypotheses.
  The theory is Tamarin's export of `dnp3.spthy`'s model, and the proofs are those of
  `Distribution/examples/jcs18/dnp3/Dnp3DYProofs.lean`: the export prints right-nested tuples flat (`tpc`,
  `tuple_tail_pub`, `wfr_flat`, `senc_sks_flat`) and conjunctions nested to the left, and its rule
  `authority_asymm_priv_key_reveal` never fires, as no rule stores `!AuthorityPrivateKey`.
  The notes below are those of `dnp3.spthy`.

  An update key's label is that of its method (`ukLab K method keys`): an initial key is corrupt
  once revealed; a key the user sends under an authority key `AK` also once `AK` is revealed; a key
  sent under an outstation's public key `pk(o)` also once `o` is revealed. Authority keys and
  private keys are corrupt once revealed; the user's `senc(<USR, UK, CD>, AK)` and
  `aenc(<USR, UK, CD>, pk(o))` are honest encryptions, as `UK`'s label is corrupt once the key's is.

  Session keys (`session_key_secrecy`, `sessionkeys_sourced`, `skiup_agreement`; design document
  §16, D88): a session key is corrupt once revealed or once the update key it was made under is
  (`cdLab`, `mdLab`), and an update key's encryption predicate names the `NewSKs` of the session
  keys it carries. The outstation's update key is corrupt, or a user's update key of a link of its
  pairing (`outKey`). In the asymmetric method the outstation accepts an update key under `pk(o)`
  signed by the user, and Tamarin's proof relies on `pk(o)` never being sent: with the user's
  private key revealed, an attacker who knew `pk(o)` could send its own update key. The proof
  gives public keys the label of their private key (`pkLabel`, D88: `pk(o)` is publishable only
  once `o` is), and the signature predicate of `pk(o)` (`aencOk`) names the update key's
  `NewUpdateKey` of `o`'s link (the fresh value two positions before `o`, D62), so a received
  `aenc(<USR, UK, CD>, pk(o))` is that link user's, unless `o` was revealed.

  (This proof uses its own copy of the theory. `Distribution/examples/jcs18/dnp3/Dnp3Proofs.lean` proves
  `countervalue_uniqueness` of the same theory.)
-/
import Distribution.examples.jcs18.trace_existence.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmTraceExists

#tamarin_proof_traces roles [("hmac", Tamarin.Role.macR)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- `a` was logged. -/
def actAt (tr : ExecTrace) (a : Action) : Prop := ∃ j, ActionAt tr j (LAction.user a)

theorem actAt_later {tr1 tr2 : ExecTrace} {a : Action} (hle : tr1 ≤ tr2) (h : actAt tr1 a) : actAt tr2 a :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- Corrupt once the reveal `f k` is logged. -/
def revLabel (f : Bytes → Action) (k : Bytes) : Label where
  IsCorrupt tr := actAt tr (f k)
  isCorrupt_mono _ _ hle := actAt_later hle

abbrev akLabel := revLabel Action.AuthorityKeyReveal
abbrev upLabel := revLabel Action.UserPrivateKeyReveal
abbrev opLabel := revLabel Action.OutstationPrivateKeyReveal

/-- An update key of the method `meth` with the keys `keys`. -/
def ukLab (K meth keys : Bytes) : Label where
  IsCorrupt tr := actAt tr (Action.UpdateKeyReveal K) ∨
    (meth = pub "Symmetric" ∧ actAt tr (Action.AuthorityKeyReveal keys)) ∨
    (meth = pub "Asymmetric" ∧ actAt tr (Action.OutstationPrivateKeyReveal keys))
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (actAt_later hle) (Or.imp (And.imp_right (actAt_later hle)) (And.imp_right (actAt_later hle)))

/-- A session key of the control direction made under the update key `K` of the method `meth` with
    the keys `keys`: corrupt once revealed, or once the update key is. -/
def cdLab (c K meth keys : Bytes) : Label where
  IsCorrupt tr := actAt tr (Action.CDSKReveal c) ∨ (ukLab K meth keys).IsCorrupt tr
  isCorrupt_mono _ _ hle := fun h => h.imp (actAt_later hle) ((ukLab K meth keys).isCorrupt_mono _ _ hle)

/-- A session key of the monitoring direction, as `cdLab`. -/
def mdLab (m K meth keys : Bytes) : Label where
  IsCorrupt tr := actAt tr (Action.MDSKReveal m) ∨ (ukLab K meth keys).IsCorrupt tr
  isCorrupt_mono _ _ hle := fun h => h.imp (actAt_later hle) ((ukLab K meth keys).isCorrupt_mono _ _ hle)

/-- An authority key's, an outstation key's and a user key's usages name them (a user key also its link). -/
def akUsage (AK : Bytes) : Usage := { type := "DNP3AuthorityKey", tag := "", data := some AK }
def opUsage (o : Bytes) : Usage := { type := "DNP3OutstationKey", tag := "", data := some o }
def upUsage (up l : Bytes) : Usage := { type := "DNP3UserKey", tag := "", data := some ⟪up, l⟫ }
/-- The usage of the update key `K` of the link `l`, made by the method `meth` with the keys `keys`. -/
def ukUsage (K l meth keys : Bytes) : Usage :=
  { type := "DNP3UpdateKey", tag := "", data := some ⟪K, l, meth, keys⟫ }

/-- The fresh value `n` positions after (before) the fresh value `v` (D62). -/
def shiftFresh (v : Bytes) (n : Nat) : Bytes :=
  match v.view? Random.BytesPart.Functor with
  | some r => freshAt (r.timestamp + n)
  | none => v
def backFresh (v : Bytes) (n : Nat) : Bytes :=
  match v.view? Random.BytesPart.Functor with
  | some r => freshAt (r.timestamp - n)
  | none => v

theorem shiftFresh_freshAt (t n : Nat) : shiftFresh (freshAt t) n = freshAt (t + n) := by
  simp [shiftFresh, freshAt, BytesView.view?_pack]
theorem backFresh_freshAt (t n : Nat) : backFresh (freshAt t) n = freshAt (t - n) := by
  simp [backFresh, freshAt, BytesView.view?_pack]

/-- The link `l` of the pairing `(a, u, o)`: its initial step logged `Unique(<a, u, o>)` and
    `Distinct(u, o)`, and `l` is the fresh value of the position before that step's last two (D62). -/
def pairing (l a u o : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Unique ⟪a, u, o⟫)) ∧
    ActionAt tr j (LAction.user (Action.Distinct u o)) ∧ l = freshAt (j - 3)

theorem pairing_later {l a u o : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : pairing l a u o tr1) :
    pairing l a u o tr2 :=
  let ⟨j, h1, h2, h3⟩ := h; ⟨j, actionAt_later hle h1, actionAt_later hle h2, h3⟩

/-- Two links whose pairings `(ak, u, o)` and `(ak, u, o')` match up to `o' = o ∨ o' = u`: one link,
    by the restrictions (`link_eq`). -/
def linkRel (l' l : Bytes) (trE : ExecTrace) : Prop :=
  ∃ ak u o o', pairing l' ak u o trE ∧ pairing l ak u o' trE ∧ (o' = o ∨ o' = u)

theorem linkRel_later {l' l : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : linkRel l' l tr1) :
    linkRel l' l tr2 :=
  let ⟨ak, u, o, o', h1, h2, h3⟩ := h; ⟨ak, u, o, o', pairing_later hle h1, pairing_later hle h2, h3⟩

/-- The usage of a session key of the direction `d` (`'control'` or `'monitor'`) made for the link `l`. -/
def skUsage (d l : Bytes) : Usage := { type := "DNP3SessionKey", tag := "", data := some ⟪d, l⟫ }
theorem uk_ne_sk {K L meth ks d l : Bytes} (h : ukUsage K L meth ks = skUsage d l) : False := by
  simp [ukUsage,skUsage] at h
/-- A reply `<c, u', hmac(m, k)>` of the mode `mode` and the direction `d` was sent for a link that
    matches `l`, by the user `u'` of that link's pairing. -/
def sentMac (d l c mode m k : Bytes) (tr : ExecTrace) : Prop :=
  ∃ l' u' a' o'', actAt tr (Action.SentASDU l' ⟪c, u', hmac(m, k)⟫ mode d) ∧ linkRel l l' tr ∧ pairing l' a' u' o'' tr

theorem sentMac_later {d l c mode m k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : sentMac d l c mode m k tr1) :
    sentMac d l c mode m k tr2 :=
  let ⟨l', u', a', o'', h1, h2, h3⟩ := h
  ⟨l', u', a', o'', actAt_later hle h1, linkRel_later hle h2, pairing_later hle h3⟩

/-- What a MAC under a session key of the direction `d` for the link `l` says: a normal reply
    `<c, ac, asdu>` or an aggressive one `<'amode', c, ch, asdu>` (with a public `asdu`) was sent. -/
def asduMac (d l m k : Bytes) (tr : ExecTrace) : Prop :=
  (∀ c ac asdu, m = ⟪c, ac, asdu⟫ → isPub asdu = true → sentMac d l c (pub "normal") m k tr) ∧
  (∀ c ch asdu, m = ⟪pub "amode", c, ch, asdu⟫ → isPub asdu = true → sentMac d l c (pub "aggressive") m k tr)

theorem asduMac_later {d l m k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : asduMac d l m k tr1) :
    asduMac d l m k tr2 :=
  ⟨fun c ac asdu hm hp => sentMac_later hle (h.1 c ac asdu hm hp),
   fun c ch asdu hm hp => sentMac_later hle (h.2 c ch asdu hm hp)⟩

/-- The keys `keys` that a party stores with an update key of the method `meth` whose usage names the
    keys `ks`: the outstation's private key `o` of `ks = <o, up>` for the asymmetric method, `ks`
    itself otherwise. -/
def keysRel (meth ks keys : Bytes) : Prop :=
  (meth = pub "Asymmetric" → ∃ up, ks = ⟪keys, up⟫) ∧ (meth ≠ pub "Asymmetric" → ks = keys)

/-- A symmetric-method update key `uk` of the link `l` of the pairing `(A, usr, o)`, for the predicates. -/
def ukKeyS [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (uk l A usr o : Bytes) (tr : ProofTrace) : Prop :=
  uk.WellFormed tr ∧ uk.label tr = ukLab uk (pub "Symmetric") A ∧
    uk.HasUsage (ukUsage uk l (pub "Symmetric") A) tr ∧ pairing l A usr o tr.erase ∧
    actAt tr.erase (Action.NewUpdateKey l uk (pub "Symmetric") A)

/-- What a user may sign: an asymmetric-method update key of its link, under an outstation's public
    key. -/
abbrev upSign [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (u : Usage) (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ up l, u = upUsage up l → ∀ x usr uk cdb o, m = ⟪x, aenc(⟪usr, uk, cdb⟫, pk(o))⟫ →
    actAt tr.erase (Action.NewUpdateKey l uk (pub "Asymmetric") ⟪o, up⟫)

/-- What a party may encrypt under the public key `pk(o)` (D88): an asymmetric-method update key of the
    link of `o` (the fresh value two positions before `o`, D62), with its label and usage. -/
def aencOk [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (o m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ usr uk cd, m = ⟪usr, uk, cd⟫ → ∃ up,
    actAt tr.erase (Action.NewUpdateKey (backFresh o 2) uk (pub "Asymmetric") ⟪o, up⟫) ∧ uk.WellFormed tr ∧
    uk.HasUsage (ukUsage uk (backFresh o 2) (pub "Asymmetric") ⟪o, up⟫) tr ∧ uk.label tr = ukLab uk (pub "Asymmetric") o

instance preds : AppPreds where
  encPred u m tr :=
    (∀ A, u = akUsage A → ∀ usr uk cd, m = ⟪usr, uk, cd⟫ → isPub usr = true ∧ ∃ l o, ukKeyS uk l A usr o tr) ∧
    (∀ o, u = opUsage o → ∀ usr uk cd, m = ⟪usr, uk, cd⟫ →
      uk.WellFormed tr ∧ ∃ l keys, uk.HasUsage (ukUsage uk l (pub "Asymmetric") keys) tr) ∧
    (∀ K l meth keys, u = ukUsage K l meth keys → ∀ c k s, m = ⟪c, k, s⟫ →
      k.WellFormed tr ∧ k.HasUsage (skUsage (pub "monitor") l) tr ∧ c.WellFormed tr ∧ c.HasUsage (skUsage (pub "control") l) tr ∧ ∃ keys', keysRel meth keys keys' ∧
        actAt tr.erase (Action.NewSKs l K c k meth keys') ∧ c.label tr = cdLab c K meth keys' ∧
        k.label tr = mdLab k K meth keys')
  signPred := upSign
  signPredK k u m tr := upSign u m tr ∧ ∀ o, k = pk(o) → aencOk o m tr
  pkLabel := some fun _ => Label.secret
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := (∀ K l keys, k.usage tr = ukUsage K l (pub "Symmetric") keys → ∀ x y z w, m = ⟪x, y, z, w⟫ →
    ∃ a u o, pairing l a u o tr.erase ∧ (x = o ∨ x = u)) ∧
    (∀ d l, k.usage tr = skUsage d l → asduMac d l m k tr.erase)

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 hwf hle h
    have he := Trace.erase.mono _ _ hle
    refine ⟨fun A hu usr uk cd hm => ?_, fun o hu usr uk cd hm => ?_, fun K l meth keys hu c k s hm => ?_⟩
    · obtain ⟨hpu, l, o, hw, hl, hus, hp, hn⟩ := h.1 A hu usr uk cd hm
      exact ⟨hpu, l, o, Bytes.WellFormed.mono uk tr1 tr2 hle hw, by rw [← Bytes.label.mono uk tr1 tr2 hle hw]; exact hl,
        Bytes.HasUsage.mono uk _ tr1 tr2 hw hle hus, pairing_later he hp, actAt_later he hn⟩
    · obtain ⟨hw, l, keys, hus⟩ := h.2.1 o hu usr uk cd hm
      exact ⟨Bytes.WellFormed.mono uk tr1 tr2 hle hw, l, keys, Bytes.HasUsage.mono uk _ tr1 tr2 hw hle hus⟩
    · obtain ⟨hw, hus, hcw, hcu, keys', hr, hn, hcl, hkl⟩ := h.2.2 K l meth keys hu c k s hm
      exact ⟨Bytes.WellFormed.mono k tr1 tr2 hle hw, Bytes.HasUsage.mono k _ tr1 tr2 hw hle hus,
        Bytes.WellFormed.mono c tr1 tr2 hle hcw, Bytes.HasUsage.mono c _ tr1 tr2 hcw hle hcu, keys', hr, actAt_later he hn,
        by rw [← Bytes.label.mono c tr1 tr2 hle hcw]; exact hcl, by rw [← Bytes.label.mono k tr1 tr2 hle hw]; exact hkl⟩
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h up l hu x usr uk cdb o hm
    exact actAt_later (Trace.erase.mono _ _ hle) (h up l hu x usr uk cdb o hm)
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    refine ⟨fun up l hu x usr uk cdb o hm => actAt_later (Trace.erase.mono _ _ hle) (h.1 up l hu x usr uk cdb o hm),
      fun o ho usr uk cd hm => ?_⟩
    obtain ⟨up, hn, hw, hus, hl⟩ := h.2 o ho usr uk cd hm
    exact ⟨up, actAt_later (Trace.erase.mono _ _ hle) hn, Bytes.WellFormed.mono uk tr1 tr2 hle hw,
      Bytes.HasUsage.mono uk _ tr1 tr2 hw hle hus, by rw [← Bytes.label.mono uk tr1 tr2 hle hw]; exact hl⟩)
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 hwk _ hle h
    constructor
    · intro K l keys hu x y z w hm
      rw [← Bytes.usage.mono k tr1 tr2 hle hwk] at hu
      obtain ⟨a,u,o,hp,ho⟩ := h.1 K l keys hu x y z w hm
      exact ⟨a,u,o,pairing_later (Trace.erase.mono _ _ hle) hp,ho⟩
    · intro d l hu
      rw [← Bytes.usage.mono k tr1 tr2 hle hwk] at hu
      exact asduMac_later (Trace.erase.mono _ _ hle) (h.2 d l hu)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A label equation of a value that satisfies its invariant holds on later traces. -/
theorem labEq_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hI : x.Invariant tr1)
    (h : x.label tr1 = L) : x.label tr2 = L := by
  rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hI)]; exact h

/-- A key with the label `L`. -/
def keyL (k : Bytes) (L : Label) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = L

theorem keyL_later {k : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyL k L tr1) : keyL k L tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, by
    rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

/-- A key with the label `L` and the usage `u`. -/
def keyLU (k : Bytes) (L : Label) (u : Usage) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = L ∧ k.HasUsage u tr

theorem keyLU_later {k : Bytes} {L : Label} {u : Usage} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : keyLU k L u tr1) : keyLU k L u tr2 := lift3 hle h

/-- The link of a user `uid` and of an outstation `oid` (D62). -/
abbrev linkU (uid : Bytes) : Bytes := shiftFresh uid 6
abbrev linkO (oid : Bytes) : Bytes := shiftFresh oid 5

/-- A key that a MAC may use without the update keys' MAC predicate: publishable, or not of a
    symmetric-method update key's usage. -/
def skOk (c : Bytes) (tr : ProofTrace) : Prop :=
  c.Publishable tr ∨ ∀ K l keys, c.usage tr ≠ ukUsage K l (pub "Symmetric") keys

theorem skOk_later {c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hc : c.Invariant tr1) (h : skOk c tr1) :
    skOk c tr2 := by
  rcases h with h | h
  · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle h)
  · right; intro K l keys hu
    rw [← Bytes.usage.mono c tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hc)] at hu
    exact h K l keys hu

/-- Where a symmetric-method update key came from: it is corrupt, or it is the update key of a link
    `l'` whose pairing `(ak, u, o)` matches the pairing `(ak, u, o')` of `l` up to `o' = o ∨ o' = u`. -/
def srcOkS (l uk ak : Bytes) (tr : ProofTrace) : Prop :=
  (ukLab uk (pub "Symmetric") ak).IsCorrupt tr.erase ∨ ∃ l' u o o',
    actAt tr.erase (Action.NewUpdateKey l' uk (pub "Symmetric") ak) ∧
    pairing l' ak u o tr.erase ∧ pairing l ak u o' tr.erase ∧ (o' = o ∨ o' = u)

theorem srcOkS_later {l uk ak : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : srcOkS l uk ak tr1) :
    srcOkS l uk ak tr2 := by
  have he := Trace.erase.mono _ _ hle
  rcases h with h | ⟨l', u, o, o', h1, h2, h3, h4⟩
  · exact .inl ((ukLab uk _ ak).isCorrupt_mono _ _ he h)
  · exact .inr ⟨l', u, o, o', actAt_later he h1, pairing_later he h2, pairing_later he h3, h4⟩

/-- A party's update key, by its method. -/
def keyOk (L K meth keys : Bytes) (tr : ProofTrace) : Prop :=
  K.Invariant tr ∧ (K.Publishable tr ∨ ∃ l m' k', K.HasUsage (ukUsage K l m' k') tr) ∧
    (meth = pub "Symmetric" → srcOkS L K keys tr) ∧ (meth = pub "Asymmetric" → isFresh keys = true)

theorem keyOk_later {L K meth keys : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk L K meth keys tr1) :
    keyOk L K meth keys tr2 := by
  obtain ⟨hi, hu, hs, ha⟩ := h
  have hwf := Bytes.wellFormed_of_invariant _ _ hi
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hi, ?_, fun hm => srcOkS_later hle (hs hm), ha⟩
  rcases hu with hp | ⟨l, m', k', hu⟩
  · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
  · exact .inr ⟨l, m', k', Bytes.HasUsage.mono K _ tr1 tr2 hwf hle hu⟩

/-- A user's pending update key confirmation: a MAC under its new symmetric-method key, or a
    signature on its new asymmetric-method key. -/
def kccOk (L k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧
    (∀ x K, k = hmac(x, K) → K.Invariant tr ∧ ∃ a u o, pairing L a u o tr.erase ∧
      actAt tr.erase (Action.NewUpdateKey L K (pub "Symmetric") a) ∧
      K.HasUsage (ukUsage K L (pub "Symmetric") a) tr ∧ K.label tr = ukLab K (pub "Symmetric") a) ∧
    (∀ x usr K cdb o up, k = sign(⟪x, aenc(⟪usr, K, cdb⟫, pk(o))⟫, up) → K.Invariant tr ∧
      actAt tr.erase (Action.NewUpdateKey L K (pub "Asymmetric") ⟪o, up⟫) ∧
      K.HasUsage (ukUsage K L (pub "Asymmetric") ⟪o, up⟫) tr ∧ K.label tr = ukLab K (pub "Asymmetric") o)

theorem kccOk_later {L k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : kccOk L k tr1) : kccOk L k tr2 := by
  have he := Trace.erase.mono _ _ hle
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, fun x K hk => ?_, fun x usr K cdb o up hk => ?_⟩
  · obtain ⟨hKI, a, u, o, hp, hn, hu, hl⟩ := h.2.1 x K hk
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hKI, a, u, o, pairing_later he hp, actAt_later he hn,
      Bytes.HasUsage.mono K _ tr1 tr2 (Bytes.wellFormed_of_invariant _ _ hKI) hle hu, labEq_later hle hKI hl⟩
  · obtain ⟨hKI, hn, hu, hl⟩ := h.2.2 x usr K cdb o up hk
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hKI, actAt_later he hn,
      Bytes.HasUsage.mono K _ tr1 tr2 (Bytes.wellFormed_of_invariant _ _ hKI) hle hu, labEq_later hle hKI hl⟩

/-- A party's fixed state: its authority key, its link's pairing, its user's private key (with the
    link) and its outstation's private key (the fresh value two positions after the link, D62). -/
def invOk (L ak u o l up po : Bytes) (tr : ProofTrace) : Prop :=
  keyLU ak (akLabel ak) (akUsage ak) tr ∧ pairing l ak u o tr.erase ∧ l = L ∧
    keyLU up (upLabel up) (upUsage up l) tr ∧ keyLU po (opLabel po) (opUsage po) tr ∧ backFresh po 2 = l

theorem invOk_later {L ak u o l up po : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : invOk L ak u o l up po tr1) :
    invOk L ak u o l up po tr2 :=
  ⟨keyLU_later hle h.1, pairing_later (Trace.erase.mono _ _ hle) h.2.1, h.2.2.1, keyLU_later hle h.2.2.2.1,
    keyLU_later hle h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A user's update key `K` (of its link `L`): its usage names the link, the method and keys `ks`
    that the stored keys `keys` come from, and its label is that of its method. -/
def ownKey (L K meth keys : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ks, K.HasUsage (ukUsage K L meth ks) tr ∧ keysRel meth ks keys ∧ K.label tr = ukLab K meth keys

theorem ownKey_later {L K meth keys : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hI : K.Invariant tr1)
    (h : ownKey L K meth keys tr1) : ownKey L K meth keys tr2 :=
  let ⟨ks, hu, hr, hl⟩ := h
  ⟨ks, Bytes.HasUsage.mono K _ tr1 tr2 (Bytes.wellFormed_of_invariant _ _ hI) hle hu, hr, labEq_later hle hI hl⟩

/-- An outstation's update key `K` (of its link `L`): corrupt, or a user's update key of a link of
    its pairing (`linkRel`). -/
def outKey (L K meth keys : Bytes) (tr : ProofTrace) : Prop :=
  (K.Publishable tr ∧ (ukLab K meth keys).IsCorrupt tr.erase) ∨ ∃ l' ks, K.HasUsage (ukUsage K l' meth ks) tr ∧ keysRel meth ks keys ∧
    K.label tr = ukLab K meth keys ∧ linkRel l' L tr.erase

theorem outKey_later {L K meth keys : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hI : K.Invariant tr1)
    (h : outKey L K meth keys tr1) : outKey L K meth keys tr2 := by
  have he := Trace.erase.mono _ _ hle
  rcases h with h | ⟨l', ks, hu, hr, hl, hlr⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1,(ukLab K meth keys).isCorrupt_mono _ _ he h.2⟩
  · exact .inr ⟨l', ks, Bytes.HasUsage.mono K _ tr1 tr2 (Bytes.wellFormed_of_invariant _ _ hI) hle hu, hr,
      labEq_later hle hI hl, linkRel_later he hlr⟩

/-- Session keys `c`, `m` under the update key `uk`, for the link `L`: publishable with `uk` corrupt,
    or with labels under `uk` and usages of a link that matches `L`. -/
def sessOk (meth keys uk c m L : Bytes) (tr : ProofTrace) : Prop :=
  (c.Publishable tr ∧ m.Publishable tr ∧ (ukLab uk meth keys).IsCorrupt tr.erase) ∨
    (c.label tr = cdLab c uk meth keys ∧ m.label tr = mdLab m uk meth keys ∧ ∃ l, linkRel l L tr.erase ∧
      c.HasUsage (skUsage (pub "control") l) tr ∧ m.HasUsage (skUsage (pub "monitor") l) tr)

theorem sessOk_later {meth keys uk c m L : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hc : c.Invariant tr1)
    (hm : m.Invariant tr1) (h : sessOk meth keys uk c m L tr1) : sessOk meth keys uk c m L tr2 := by
  have he := Trace.erase.mono _ _ hle
  have wc := Bytes.wellFormed_of_invariant _ _ hc
  have wm := Bytes.wellFormed_of_invariant _ _ hm
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, l, h3, h4, h5⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle h1, Bytes.Publishable.mono_fast _ _ _ hle h2,
      (ukLab uk meth keys).isCorrupt_mono _ _ he h3⟩
  · exact .inr ⟨by rw [← Bytes.label.mono _ _ _ hle wc]; exact h1, by rw [← Bytes.label.mono _ _ _ hle wm]; exact h2,
      l, linkRel_later he h3, Bytes.HasUsage.mono _ _ _ _ wc hle h4, Bytes.HasUsage.mono _ _ _ _ wm hle h5⟩

/-- A party's session keys: in the state `'OK'`, made under an update key that its step logged. -/
def sessKeysOk (L st c m uk meth keys : Bytes) (tr : ProofTrace) : Prop :=
  st.Publishable tr ∧ c.Invariant tr ∧ m.Invariant tr ∧
    (st = pub "OK" → actAt tr.erase (Action.UpdateKeyUsedForSKs L uk c m meth keys) ∧ sessOk meth keys uk c m L tr)

theorem sessKeysOk_later {L st c m uk meth keys : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : sessKeysOk L st c m uk meth keys tr1) :
    sessKeysOk L st c m uk meth keys tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    Bytes.Invariant.mono_fast _ _ _ hle h.2.2.1, fun hs => let ⟨h1, h2⟩ := h.2.2.2 hs
      ⟨actAt_later (Trace.erase.mono _ _ hle) h1, sessOk_later hle h.2.1 h.2.2.1 h2⟩⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_UpdateKey _ k => ∃ meth keys, keyL k (ukLab k meth keys) tr
    | .CDSKToReveal k => k.Invariant tr ∧ ∃ K meth keys, k.label tr = cdLab k K meth keys
    | .MDSKToReveal k => k.Invariant tr ∧ ∃ K meth keys, k.label tr = mdLab k K meth keys
    | .F_AuthorityKey k => keyLU k (akLabel k) (akUsage k) tr
    | .UserPrivateKey k => keyL k (upLabel k) tr
    | .OutstationPrivateKey k => keyL k (opLabel k) tr
    | .AuthorityPrivateKey _ => False
    | .L_Counter _ v => v.Publishable tr
    | .L_XCounterValue _ v => v.Publishable tr
    | .L_OutstationState _ ksq _ _ c m st => ksq.Publishable tr ∧ c.Publishable tr ∧ m.Publishable tr ∧
        st.Publishable tr
    | .F_OutstationInvariants oid ak u o l opk pko pku =>
        ∃ up, pko = pk(opk) ∧ pku = pk(up) ∧ invOk (linkO oid) ak u o l up opk tr
    | .F_OutWaitForReply _ ksq _ _ c m ch => ksq.Publishable tr ∧ c.Publishable tr ∧ m.Publishable tr ∧
        ch.Publishable tr
    | .F_OutCCSInvariant _ _ ac => ac.Publishable tr
    | .L_UserState _ _ _ c m st => c.Publishable tr ∧ m.Publishable tr ∧
        ∀ x, st = ⟪pub "WaitForReply", x⟫ → x.Publishable tr
    | .F_UserInvariants uid ak u o l upk pko pku =>
        ∃ po, pko = pk(po) ∧ pku = pk(upk) ∧ invOk (linkU uid) ak u o l upk po tr
    | .F_UserWaitForReply _ _ _ c m ch => c.Publishable tr ∧ m.Publishable tr ∧ ch.Publishable tr
    | .F_UserMCSInvariant _ _ ac => ac.Publishable tr
    | .UserUpdateKey uid _ k meth keys => keyOk (linkU uid) k meth keys tr ∧ ownKey (linkU uid) k meth keys tr
    | .F_UserSessKeys uid _ st c m uk meth keys => sessKeysOk (linkU uid) st c m uk meth keys tr
    | .L_OutSentKeyStatus _ x => x.Publishable tr
    | .OutUpdateKey oid _ k meth keys => keyOk (linkO oid) k meth keys tr ∧ outKey (linkO oid) k meth keys tr
    | .F_OutSessKeys oid _ st c m uk meth keys => sessKeysOk (linkO oid) st c m uk meth keys tr
    | .OutUpdateKeyChallenge _ cd => cd.Publishable tr
    | .F_WaitForKCC uid _ _ c m k => c.Publishable tr ∧ m.Publishable tr ∧ kccOk (linkU uid) k tr
    | .UserCCSInvariant _ _ ci ac => ci.Publishable tr ∧ ac.Publishable tr
    | .OutMCSInvariant _ _ ci ac => ci.Publishable tr ∧ ac.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have P := fun (x : Bytes) (hx : x.Publishable tr1) => Bytes.Publishable.mono_fast x tr1 tr2 hle hx
    have I := fun (x : Bytes) (hx : x.Invariant tr1) => Bytes.Invariant.mono_fast x tr1 tr2 hle hx
    cases f with
    | F_UpdateKey _ k => obtain ⟨m, ks, hk⟩ := h; exact ⟨m, ks, keyL_later hle hk⟩
    | CDSKToReveal k => obtain ⟨hI, K, m, ks, hl⟩ := h; exact ⟨I _ hI, K, m, ks, labEq_later hle hI hl⟩
    | MDSKToReveal k => obtain ⟨hI, K, m, ks, hl⟩ := h; exact ⟨I _ hI, K, m, ks, labEq_later hle hI hl⟩
    | F_AuthorityKey k => exact keyLU_later hle h
    | UserPrivateKey k => exact keyL_later hle h
    | OutstationPrivateKey k => exact keyL_later hle h
    | AuthorityPrivateKey _ => exact h
    | L_Counter _ v => exact P _ h
    | L_XCounterValue _ v => exact P _ h
    | L_OutstationState _ ksq _ _ c m st => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2.1, P _ h.2.2.2⟩
    | F_OutstationInvariants => obtain ⟨up, h1, h2, h3⟩ := h; exact ⟨up, h1, h2, invOk_later hle h3⟩
    | F_OutWaitForReply _ ksq _ _ c m ch => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2.1, P _ h.2.2.2⟩
    | F_OutCCSInvariant _ _ ac => exact P _ h
    | L_UserState _ _ _ c m st => exact ⟨P _ h.1, P _ h.2.1, fun x hx => P _ (h.2.2 x hx)⟩
    | F_UserInvariants => obtain ⟨po, h1, h2, h3⟩ := h; exact ⟨po, h1, h2, invOk_later hle h3⟩
    | F_UserWaitForReply _ _ _ c m ch => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2⟩
    | F_UserMCSInvariant _ _ ac => exact P _ h
    | UserUpdateKey _ _ k _ _ => exact ⟨keyOk_later hle h.1, ownKey_later hle h.1.1 h.2⟩
    | F_UserSessKeys => exact sessKeysOk_later hle h
    | L_OutSentKeyStatus _ x => exact P _ h
    | OutUpdateKey _ _ k _ _ => exact ⟨keyOk_later hle h.1, outKey_later hle h.1.1 h.2⟩
    | F_OutSessKeys => exact sessKeysOk_later hle h
    | OutUpdateKeyChallenge _ cd => exact P _ h
    | F_WaitForKCC _ _ _ c m k => exact ⟨P _ h.1, P _ h.2.1, kccOk_later hle h.2.2⟩
    | UserCCSInvariant _ _ ci ac => exact ⟨P _ h.1, P _ h.2⟩
    | OutMCSInvariant _ _ ci ac => exact ⟨P _ h.1, P _ h.2⟩

/-- A session key of the direction `dir` is corrupt: its update key is, or its own reveal. -/
def keyBad (dir meth keys uk cdsk mdsk : Bytes) (trL : ExecTrace) : Prop :=
  (ukLab uk meth keys).IsCorrupt trL ∨ (dir = pub "control" ∧ actAt trL (Action.CDSKReveal cdsk)) ∨
    (dir = pub "monitor" ∧ actAt trL (Action.MDSKReveal mdsk))

/-- A session key's label by its direction. -/
def keyLab (dir meth keys k uk : Bytes) (tr : ProofTrace) : Prop :=
  (dir = pub "control" → k.label tr = cdLab k uk meth keys) ∧ (dir = pub "monitor" → k.label tr = mdLab k uk meth keys)

/-- The shape of a reply's MAC message: normal `<c, ac, asdu>` or aggressive `<'amode', c, ch, asdu>`. -/
def shapeOk (mode c m : Bytes) : Prop :=
  (mode = pub "normal" ∧ ∃ ac asdu, m = ⟪c, ac, asdu⟫ ∧ isPub asdu = true) ∨
    (mode = pub "aggressive" ∧ ∃ ch asdu, m = ⟪pub "amode", c, ch, asdu⟫ ∧ isPub asdu = true)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .SentASDU l ar mode dir => ∃ c u m k, ar = ⟪c, u, hmac(m, k)⟫ ∧ k.Invariant tr ∧ shapeOk mode c m ∧
        (k.Publishable tr ∨ ∃ l0, k.usage tr = skUsage dir l0 ∧ linkRel l0 l tr.erase)
    | .AuthASDU l ar mode dir => ∃ cdsk mdsk uk meth keys, LAction.user (Action.UsingSessKeys cdsk mdsk uk meth keys) ∈ acts ∧
        ∃ k, actAt tr.erase (Action.UpdateKeyUsedForSKs l uk cdsk mdsk meth keys) ∧ k.Invariant tr ∧
          ((dir = pub "control" ∧ k = cdsk) ∨ (dir = pub "monitor" ∧ k = mdsk)) ∧
          (keyBad dir meth keys uk cdsk mdsk tr.erase ∨ (keyLab dir meth keys k uk tr ∧ ∃ c u m l0 a o, ar = ⟪c, u, hmac(m, k)⟫ ∧
            pairing l a u o tr.erase ∧ k.usage tr = skUsage dir l0 ∧ linkRel l0 l tr.erase ∧
            sentMac dir l0 c mode m k tr.erase))

    | .NewUpdateKey l uk meth keys => uk.Invariant tr ∧ (meth ≠ pub "Asymmetric" → uk.label tr = ukLab uk meth keys) ∧
        (∀ o up, keys = ⟪o, up⟫ → meth = pub "Asymmetric" → uk.label tr = ukLab uk meth o) ∧
        uk.HasUsage (ukUsage uk l meth keys) tr ∧
        (meth = pub "Initial" ∧ keys = pub "usb_stick" ∨ meth = pub "Symmetric" ∧ isFresh keys = true ∨
          meth = pub "Asymmetric" ∧ uk = freshAt (tr.length - 1) ∧ 0 < tr.length ∧
            ∀ l' uk' m' k', LAction.user (Action.NewUpdateKey l' uk' m' k') ∈ acts → l' = l ∧ uk' = uk ∧ m' = meth ∧ k' = keys)
    | .Sourced_UpdateKey l uk meth keys => (∀ a b, LAction.user (Action.Eq a b) ∈ acts → a = b) →
        (meth = pub "Symmetric" → srcOkS l uk keys tr) ∧
        (∀ o up, meth = pub "Asymmetric" → keys = ⟪o, up⟫ →
          (upLabel up).IsCorrupt tr.erase ∨ actAt tr.erase (Action.NewUpdateKey l uk (pub "Asymmetric") ⟪o, up⟫))
    | .NewSKs l K c m meth keys => c = freshAt (tr.length - 3) ∧ 3 ≤ tr.length ∧
        ∀ l' K' c' m' meth' keys', LAction.user (Action.NewSKs l' K' c' m' meth' keys') ∈ acts →
          l' = l ∧ K' = K ∧ c' = c ∧ m' = m ∧ meth' = meth ∧ keys' = keys
    | .Sourced_SKs l K c m meth keys => (ukLab K meth keys).IsCorrupt tr.erase ∨ ∃ l', linkRel l' l tr.erase ∧
        actAt tr.erase (Action.NewSKs l' K c m meth keys) ∧ c.WellFormed tr ∧ m.WellFormed tr ∧
        c.label tr = cdLab c K meth keys ∧ m.label tr = mdLab m K meth keys
    | .Distinct u o => 10 ≤ tr.length ∧ (∀ x y, LAction.user (Action.Distinct x y) ∈ acts → x = u ∧ y = o) ∧
        ∃ A0, ∀ x, LAction.user (Action.Unique x) ∈ acts → ∃ y z, x = ⟪A0, y, z⟫
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem esign (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)

theorem ehmac (xs : List Bytes) : app sig "hmac" xs = node "hmac" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

theorem hmac_inj {a b c d : Bytes} (h : hmac(a, b) = hmac(c, d)) : a = c ∧ b = d := by
  rw [ehmac, ehmac] at h; simpa using (node_inj h).2

/-- A value with the label `pub` is publishable. -/
theorem fresh_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage Usage.nothing tr) :
    x.Publishable tr :=
  ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

/-- A MAC is publishable when its arguments are invariant and the MAC predicate holds, or its key is
    publishable. -/
theorem hmac_pub' {m k : Bytes} {tr : ProofTrace} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (hp : AppPreds.macPred k m tr ∨ k.Publishable tr) : hmac(m, k).Publishable tr := by
  rw [ehmac]
  have hd : ¬ ("hmac" ∈ destructors ∨ "hmac" = "pk") := by decide
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hm], by rw [shape_role (ρ := .macR) (by decide) (by decide)]; exact hp⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  simp only [hd, ↓reduceIte]
  rw [shape_role (ρ := .macR) (by decide) (by decide)]
  exact Label.canFlow_refl _ _

/-- A MAC under a key that is publishable, or not of a symmetric-method update key's usage. -/
theorem hmac_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Invariant tr) (hk : k.Invariant tr) (hs : skOk k tr) (other : ∀ d l, asduMac d l m k tr.erase) :
    hmac(m, k).Publishable tr := by
  refine hmac_pub' hm hk ?_
  rcases hs with hp | hn
  · exact .inr hp
  · exact .inl ⟨fun K l keys hu => (hn K l keys hu).elim,fun d l _ => other d l⟩

/-- A received MAC: the MAC predicate of its key, or a publishable key. -/
theorem hmac_inv {m k : Bytes} {tr : ProofTrace} (h : hmac(m, k).Publishable tr) :
    AppPreds.macPred k m tr ∨ k.Publishable tr := by
  rw [ehmac] at h
  have hi := h.1
  rw [node_Invariant, shape_role (ρ := .macR) (by decide) (by decide)] at hi
  exact hi.2

/-- The arguments of a publishable `h(x)`. -/
theorem h_pub {x : Bytes} {tr : ProofTrace} (hx : x.Publishable tr) : h(x).Publishable tr :=
  app_publishable sig_known "h" [x] (by simpa using hx)

/-- A publishable value of a well-formed rule's public variable. -/
theorem pv {x : Bytes} {tr : ProofTrace} (h : isPub x = true) : x.Publishable tr := isPub_publishable h tr

macro "pubT" : tactic => `(tactic| (refine tuple_pub (by simp) ?_; simp only [List.mem_cons, List.not_mem_nil,
  or_false, forall_eq_or_imp, forall_eq]))

theorem inv_of_pub {x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : x.Invariant tr := h.1

theorem pub_ne_pair {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem pair_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- The pending-reply clause of a user's state: for `<'WaitForReply', y>`, `y` is publishable. -/
theorem wfr_ok {y : Bytes} {tr : ProofTrace} (h : y.Publishable tr) :
    ∀ x, ⟪pub "WaitForReply", y⟫ = ⟪pub "WaitForReply", x⟫ → x.Publishable tr := by
  intro x hx
  obtain ⟨-, rfl⟩ := pair_inj hx
  exact h

theorem wfr_pub {s : String} {tr : ProofTrace} :
    ∀ x, pub s = ⟪pub "WaitForReply", x⟫ → x.Publishable tr :=
  fun _ h => (pub_ne_pair h).elim

theorem wfr_tag {t : String} (ht : t ≠ "WaitForReply") {y : Bytes} {r : List Bytes} {tr : ProofTrace} :
    ∀ x, tuple sig (pub t :: y :: r) = ⟪pub "WaitForReply", x⟫ → x.Publishable tr := by
  intro x h
  match x with
  | x => exact absurd (tuple_head (r' := []) (b' := x) (by simpa using h)) (pub_ne ht)

theorem tp2 {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a, b⟫.Publishable tr := tuple_pub (by simp) (by simp [ha, hb])
theorem tp3 {a b c : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) : ⟪a, b, c⟫.Publishable tr := tuple_pub (by simp) (by simp [ha, hb, hc])
theorem tp4 {a b c d : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) (hd : d.Publishable tr) : ⟪a, b, c, d⟫.Publishable tr :=
  tuple_pub (by simp) (by simp [ha, hb, hc, hd])
theorem tp5 {a b c d e : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) (hd : d.Publishable tr) (he : e.Publishable tr) :
    ⟪a, b, c, d, e⟫.Publishable tr := tuple_pub (by simp) (by simp [ha, hb, hc, hd, he])

/-- Tamarin's export prints right-nested tuples flat (`<a, <b, c>>` as `<a, b, c>`): a tuple is
    its head paired with the tuple of its tail. -/
theorem tpc {a b : Bytes} {rest : List Bytes} {tr : ProofTrace} (ha : a.Publishable tr)
    (hr : (tuple sig (b :: rest)).Publishable tr) : (tuple sig (a :: b :: rest)).Publishable tr :=
  show (tuple sig [a, tuple sig (b :: rest)]).Publishable tr from tp2 ha hr

theorem tuple_tail_pub {a b : Bytes} {rest : List Bytes} {tr : ProofTrace}
    (h : (tuple sig (a :: b :: rest)).Publishable tr) : (tuple sig (b :: rest)).Publishable tr :=
  tuple_args_publishable sig_known rfl (show (tuple sig [a, tuple sig (b :: rest)]).Publishable tr from h)
    (by simp) _ (by simp)

/-- `wfr_ok` for a flat pending reply `<'WaitForReply', a, b, …>`. -/
theorem wfr_flat {a b : Bytes} {rest : List Bytes} {tr : ProofTrace} (h : (tuple sig (a :: b :: rest)).Publishable tr) :
    ∀ x, tuple sig (pub "WaitForReply" :: a :: b :: rest) = ⟪pub "WaitForReply", x⟫ → x.Publishable tr := by
  intro x hx
  obtain ⟨-, rfl⟩ := pair_inj (show ⟪pub "WaitForReply", tuple sig (a :: b :: rest)⟫ = ⟪pub "WaitForReply", x⟫ from hx)
  exact h

-- `autoP`: publishability from the hypotheses, public names and variables, fresh values, tuples,
-- hashes and MACs; `autoI`: an invariant from the hypotheses, fresh values, or publishability.
syntax "autoP" : tactic
syntax "autoI" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| autoP) => `(tactic| first
    | with_reducible exact pub_publishable _ _
    | with_reducible exact Bytes.Publishable.mono_fast _ _ _ hle (by with_reducible assumption)
    | with_reducible assumption
    | with_reducible exact fresh_pub (lift3 hle (hfr _ (by decide)))
    | (with_reducible apply tp5) <;> autoP
    | (with_reducible apply tp4) <;> autoP
    | (with_reducible apply tp3) <;> autoP
    | (with_reducible apply tp2) <;> autoP
    | (with_reducible apply tpc) <;> autoP
    | (with_reducible apply h_pub) <;> autoP
    | (with_reducible apply hmac_pub) <;> first | autoI | (with_reducible assumption) | exact skOk_later hle (by autoI) (by with_reducible assumption)
    | exact pv (by simp only [hwf]))
set_option hygiene false in
macro_rules
  | `(tactic| autoI) => `(tactic| first
    | with_reducible exact Bytes.Invariant.mono_fast _ _ _ hle (by with_reducible assumption)
    | with_reducible assumption
    | with_reducible exact (lift3 hle (hfr _ (by decide))).1
    | (with_reducible apply inv_of_pub) <;> autoP)

-- `unfoldR r`: a rule's well-formedness and premises as their invariants; `goalR r`: its
-- conclusions and outputs.
set_option hygiene false in
macro "unfoldR " r:ident : tactic => `(tactic| (
  simp only [$r:ident] at hwf
  simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Prem.fact, stateInv_user,
    stateInv_In, FactInv.inv] at hprems))

set_option hygiene false in
macro "goalR " r:ident : tactic => `(tactic| (
  simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FactInv.inv,
    List.mem_singleton, true_and, and_true, imp_self, implies_true, false_implies, forall_const]))

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

/-! ### Helpers for the key-carrying messages -/

/-- The user's update key under its authority key. -/
theorem senc_uk {usr uk cd AK l o : Bytes} {tr : ProofTrace} (hu : isPub usr = true)
    (hk : keyL uk (ukLab uk (pub "Symmetric") AK) tr) (hus : uk.HasUsage (ukUsage uk l (pub "Symmetric") AK) tr)
    (hpa : pairing l AK usr o tr.erase) (hn : actAt tr.erase (Action.NewUpdateKey l uk (pub "Symmetric") AK))
    (hcd : cd.Publishable tr) (ha : keyLU AK (akLabel AK) (akUsage AK) tr) :
    senc(⟪usr, uk, cd⟫, AK).Publishable tr := by
  rw [esenc]
  have hup := isPub_publishable hu tr
  have hmI : ⟪usr, uk, cd⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by simp [hup.1, hk.1, hcd.1])
  refine senc_publishable hmI ha.1 ?_
  rcases ha.2.2 with hau | hau
  · refine .inl ⟨?_, ?_⟩
    · refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨publishable_canFlow hup _, ?_, publishable_canFlow hcd _⟩
      rw [hk.2, ha.2.1]
      intro _ _ h
      exact .inr (.inl ⟨rfl, h⟩)
    · rw [hau]
      refine ⟨fun A hA usr' uk' cd' he => ?_, fun o hO => ?_, fun K l' m' k' hK => ?_⟩
      · obtain rfl : AK = A := by simpa [akUsage] using hA
        have := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        exact ⟨hu, l, o, Bytes.wellFormed_of_invariant _ _ hk.1, hk.2, hus, hpa, hn⟩
      · simp [akUsage, opUsage] at hO
      · simp [akUsage, ukUsage] at hK
  · have hukp : uk.Publishable tr := by
      refine ⟨hk.1, ?_⟩
      rw [hk.2]
      intro trL hL hp
      have := hau trL hL hp
      rw [ha.2.1] at this
      exact .inr (.inl ⟨rfl, this⟩)
    exact .inr ⟨tuple_pub (by simp) (by simp [hup, hukp, hcd]), ⟨ha.1, hau⟩⟩

/-- The user's update key under the outstation's public key: honest (`encOk`), and the signature
    predicate of the public key (D88) names the key's `NewUpdateKey` of the outstation key's link. -/
theorem aenc_uk {usr uk cd o l up : Bytes} {tr : ProofTrace} (hu : usr.Publishable tr)
    (hk : keyL uk (ukLab uk (pub "Asymmetric") o) tr)
    (hus : uk.HasUsage (ukUsage uk l (pub "Asymmetric") ⟪o, up⟫) tr)
    (hcd : cd.Publishable tr) (ho : keyLU o (opLabel o) (opUsage o) tr) (hbo : backFresh o 2 = l)
    (hn : actAt tr.erase (Action.NewUpdateKey l uk (pub "Asymmetric") ⟪o, up⟫)) :
    aenc(⟪usr, uk, cd⟫, pk(o)).Publishable tr := by
  rw [eaenc, epk]
  have hmI : ⟪usr, uk, cd⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by simp [hu.1, hk.1, hcd.1])
  refine aenc_publishable_sig hmI ho.1 (Bytes.wellFormed_of_invariant _ _ ho.1) ?_ (.inl ⟨?_, ?_⟩)
  · rcases ho.2.2 with hou | hou
    · refine .inl ⟨?_, ?_⟩
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow hu _, ?_, publishable_canFlow hcd _⟩
        rw [hk.2, ho.2.1]
        intro _ _ h
        exact .inr (.inr ⟨rfl, h⟩)
      · rw [hou]
        refine ⟨fun A hA => by simp [akUsage, opUsage] at hA, fun o' _ usr' uk' cd' he => ?_,
          fun K l' m' k' hK => by simp [opUsage, ukUsage] at hK⟩
        have := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        exact ⟨Bytes.wellFormed_of_invariant _ _ hk.1, l, _, hus⟩
    · have hukp : uk.Publishable tr := by
        refine ⟨hk.1, ?_⟩
        rw [hk.2]
        intro trL hL hp
        have := hou trL hL hp
        rw [ho.2.1] at this
        exact .inr (.inr ⟨rfl, this⟩)
      exact .inr (tuple_pub (by simp) (by simp [hu, hukp, hcd]))
  · intro up' l' h
    rw [node_usage] at h
    simp [upUsage, Usage.nothing] at h
  · intro o' ho' usr' uk' cd' he
    rw [epk] at ho'
    obtain rfl : o = o' := by simpa using (node_inj ho').2
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    rw [hbo]
    exact ⟨up, hn, Bytes.wellFormed_of_invariant _ _ hk.1, hus, hk.2⟩

theorem ukUsage_inj {K l m k K' l' m' k' : Bytes} (h : ukUsage K l m k = ukUsage K' l' m' k') :
    K = K' ∧ l = l' ∧ m = m' ∧ k = k' := by
  simp only [ukUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem upUsage_inj {u l u' l' : Bytes} (h : upUsage u l = upUsage u' l') : u = u' ∧ l = l' := by
  simp only [upUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  exact pair_inj h

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [epk, epk] at h; simpa using (node_inj h).2

theorem fresh_ne_pair {x a b : Bytes} (hx : isFresh x = true) (h : x = ⟪a, b⟫) : False := by
  rw [h, tuple_cons sig_known rfl] at hx
  simp [isFresh, bytes_disjoint.rnd_node] at hx

theorem fresh_ne_pk {x o : Bytes} (hx : isFresh x = true) (h : x = pk(o)) : False := by
  rw [h, epk] at hx
  simp [isFresh, bytes_disjoint.rnd_node] at hx

/-- The stored keys of an update key are determined by its usage's keys. -/
theorem keysRel_fun {meth ks k1 k2 : Bytes} (h1 : keysRel meth ks k1) (h2 : keysRel meth ks k2) : k1 = k2 := by
  by_cases hm : meth = pub "Asymmetric"
  · obtain ⟨u1, e1⟩ := h1.1 hm
    obtain ⟨u2, e2⟩ := h2.1 hm
    exact (pair_inj (e1.symm.trans e2)).1
  · exact (h1.2 hm).symm.trans (h2.2 hm)

/-- A key whose usage is `nothing` may key a MAC (`skOk`). -/
theorem skOk_nothing {c : Bytes} {tr : ProofTrace} (hI : c.Invariant tr) (hu : c.HasUsage Usage.nothing tr) :
    skOk c tr := by
  rcases hu with hu | hu
  · right; intro K l keys h; rw [hu] at h; simp [ukUsage, Usage.nothing] at h
  · exact .inl ⟨hI, hu⟩

/-- The session keys `c` and `m` that a user makes under its update key `K` (S3): the encryption is
    honest, as their labels are corrupt once `K`'s is, and the update key's encryption predicate
    names their `NewSKs`. -/
theorem senc_sks {c m s K L meth keys ks : Bytes} {tr : ProofTrace} (hs : s.Publishable tr)
    (hc : keyLU c (cdLab c K meth keys) (skUsage (pub "control") L) tr) (hm : keyLU m (mdLab m K meth keys) (skUsage (pub "monitor") L) tr)
    (hK : K.Invariant tr) (hku : K.HasUsage (ukUsage K L meth ks) tr) (hkr : keysRel meth ks keys)
    (hkl : K.label tr = ukLab K meth keys) (hn : actAt tr.erase (Action.NewSKs L K c m meth keys)) :
    senc(⟪c, m, s⟫, K).Publishable tr := by
  rw [esenc]
  have hmI : ⟪c, m, s⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by simp [hc.1, hm.1, hs.1])
  refine senc_publishable hmI hK ?_
  rcases hku with hu | hu
  · refine .inl ⟨?_, ?_⟩
    · refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, publishable_canFlow hs _⟩
      · rw [hc.2.1, hkl]; intro _ _ h; exact .inr h
      · rw [hm.2.1, hkl]; intro _ _ h; exact .inr h
    · rw [hu]
      refine ⟨fun A hA => by simp [akUsage, ukUsage] at hA, fun o hO => by simp [opUsage, ukUsage] at hO,
        fun K' l' m' k' hK' c' k s' he => ?_⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ukUsage_inj hK'
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨Bytes.wellFormed_of_invariant _ _ hm.1, hm.2.2, Bytes.wellFormed_of_invariant _ _ hc.1, hc.2.2, keys,
        hkr, hn, hc.2.1, hm.2.1⟩
  · have hKc := corrupt_of_canFlow hu
    rw [hkl] at hKc
    have hcp : c.Publishable tr := ⟨hc.1, by
      rw [hc.2.1]; intro trL hL _; exact .inr ((ukLab K meth keys).isCorrupt_mono _ _ hL hKc)⟩
    have hmp : m.Publishable tr := ⟨hm.1, by
      rw [hm.2.1]; intro trL hL _; exact .inr ((ukLab K meth keys).isCorrupt_mono _ _ hL hKc)⟩
    exact .inr ⟨tuple_pub (by simp) (by simp [hcp, hmp, hs]), ⟨hK, hu⟩⟩

/-- `senc_sks` for the flat form of `<c, m, <a, b, …>>`. -/
theorem senc_sks_flat {c m a b K L meth keys ks : Bytes} {rest : List Bytes} {tr : ProofTrace}
    (hs : (tuple sig (a :: b :: rest)).Publishable tr)
    (hc : keyLU c (cdLab c K meth keys) (skUsage (pub "control") L) tr) (hm : keyLU m (mdLab m K meth keys) (skUsage (pub "monitor") L) tr)
    (hK : K.Invariant tr) (hku : K.HasUsage (ukUsage K L meth ks) tr) (hkr : keysRel meth ks keys)
    (hkl : K.label tr = ukLab K meth keys) (hn : actAt tr.erase (Action.NewSKs L K c m meth keys)) :
    senc(tuple sig (c :: m :: a :: b :: rest), K).Publishable tr :=
  senc_sks (s := tuple sig (a :: b :: rest)) hs hc hm hK hku hkr hkl hn

/-- A received symmetric-method update key under an authority key. -/
theorem uk_received {usr uk cd AK : Bytes} {tr : ProofTrace} (hp : senc(⟪usr, uk, cd⟫, AK).Publishable tr)
    (ha : keyLU AK (akLabel AK) (akUsage AK) tr) :
    uk.Invariant tr ∧ ((uk.Publishable tr ∧ (ukLab uk (pub "Symmetric") AK).IsCorrupt tr.erase) ∨
      ∃ l o, keyL uk (ukLab uk (pub "Symmetric") AK) tr ∧ uk.HasUsage (ukUsage uk l (pub "Symmetric") AK) tr ∧
        pairing l AK usr o tr.erase ∧ actAt tr.erase (Action.NewUpdateKey l uk (pub "Symmetric") AK)) := by
  rw [esenc] at hp
  obtain ⟨hmI, hok⟩ := senc_inv hp
  have hukI := tuple_args_Invariant sig_known rfl hmI uk (by simp)
  have hany : AK.Publishable tr → (ukLab uk (pub "Symmetric") AK).IsCorrupt tr.erase := by
    intro hAp
    have := corrupt_of_canFlow hAp.2
    rw [ha.2.1] at this
    exact .inr (.inl ⟨rfl, this⟩)
  rcases hok with ⟨hflow, hep⟩ | ⟨hmp, hAp⟩
  · rcases ha.2.2 with hus | hus
    · rw [hus] at hep
      obtain ⟨-, l, o, -, hl, hu, hpa, hn⟩ := hep.1 AK rfl usr uk cd rfl
      exact ⟨hukI, .inr ⟨l, o, ⟨hukI, hl⟩, hu, hpa, hn⟩⟩
    · have hAp : AK.Publishable tr := ⟨ha.1, hus⟩
      have hmp : ⟪usr, uk, cd⟫.Publishable tr := ⟨hmI, Label.canFlow_trans _ _ _ _ hflow hAp.2⟩
      exact ⟨hukI, .inl ⟨tuple_args_publishable sig_known rfl hmp (by simp) uk (by simp), hany hAp⟩⟩
  · exact ⟨hukI, .inl ⟨tuple_args_publishable sig_known rfl hmp (by simp) uk (by simp), hany hAp⟩⟩

/-- A received asymmetric-method update key under an outstation's public key. -/
theorem uk_received_a {usr uk cd o : Bytes} {tr : ProofTrace} (hp : aenc(⟪usr, uk, cd⟫, pk(o)).Publishable tr)
    (ho : keyLU o (opLabel o) (opUsage o) tr) :
    uk.Publishable tr ∨ ∃ l keys, uk.HasUsage (ukUsage uk l (pub "Asymmetric") keys) tr := by
  rw [eaenc, epk] at hp
  obtain ⟨hmI, hok⟩ := aenc_inv hp
  rcases hok with ⟨hflow, hep⟩ | hmp
  · rcases ho.2.2 with hou | hou
    · rw [hou] at hep
      obtain ⟨-, l, keys, hu⟩ := hep.2.1 o rfl usr uk cd rfl
      exact .inr ⟨l, keys, hu⟩
    · exact .inl (tuple_args_publishable sig_known rfl ⟨hmI, Label.canFlow_trans _ _ _ _ hflow hou⟩ (by simp) uk (by simp))
  · exact .inl (tuple_args_publishable sig_known rfl hmp (by simp) uk (by simp))

/-- The session key `m` received under an update key: a MAC under it is fine. -/
theorem mdsk_ok {c m s K : Bytes} {tr : ProofTrace} (hp : senc(⟪c, m, s⟫, K).Publishable tr)
    (hK : K.Invariant tr) (hKu : K.Publishable tr ∨ ∃ l m' k', K.HasUsage (ukUsage K l m' k') tr) :
    m.Invariant tr ∧ skOk m tr := by
  rw [esenc] at hp
  obtain ⟨hmI, hok⟩ := senc_inv hp
  have hmI' := tuple_args_Invariant sig_known rfl hmI m (by simp)
  refine ⟨hmI', ?_⟩
  have hfromPub : K.Publishable tr → skOk m tr := fun hKp => by
    rcases hok with ⟨hflow, -⟩ | ⟨hmp, -⟩
    · exact .inl (tuple_args_publishable sig_known rfl ⟨hmI, Label.canFlow_trans _ _ _ _ hflow hKp.2⟩ (by simp) m (by simp))
    · exact .inl (tuple_args_publishable sig_known rfl hmp (by simp) m (by simp))
  rcases hKu with hKp | ⟨l, m', k', hu⟩
  · exact hfromPub hKp
  rcases hu with hu | hu
  · rcases hok with ⟨-, hep⟩ | ⟨hmp, -⟩
    · rw [hu] at hep
      obtain ⟨-, hmu, -⟩ := hep.2.2 K l m' k' rfl c m s rfl
      rcases hmu with hmu | hmu
      · right; intro K' l' keys h; rw [hmu] at h; simp [ukUsage, skUsage] at h
      · exact .inl ⟨hmI', hmu⟩
    · exact .inl (tuple_args_publishable sig_known rfl hmp (by simp) m (by simp))
  · exact hfromPub ⟨hK, hu⟩

theorem prefix_len {trP : ProofTrace} {i : Nat} {a : LAction Action} (h : ActionAt trP.erase i a) :
    (trP.prefix i).length = i := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt ri i _ hri
  rw [Trace.length_erase] at this
  rw [Trace.length_prefix]
  omega

/-- A link's pairing is unique: its initial step logs one `Distinct` and `Unique`s of one authority key. -/
theorem pairing_fun {trP : ProofTrace} (hinv : trP.Invariant) {l a u o a' u' o' : Bytes}
    (h1 : pairing l a u o trP.erase) (h2 : pairing l a' u' o' trP.erase) : a = a' ∧ u = u' ∧ o = o' := by
  obtain ⟨j, hu1, hd, hl⟩ := h1
  obtain ⟨j', hu2, hd', hl'⟩ := h2
  obtain ⟨ri, hri, -, hp, hdu, A0, hA⟩ := act_inv hinv hd
  obtain ⟨ri', hri', hm', hp', -⟩ := act_inv hinv hd'
  rw [prefix_len hd] at hp
  rw [prefix_len hd'] at hp'
  have := freshAt_inj (hl.symm.trans hl')
  obtain rfl : j = j' := by omega
  obtain rfl := eventLoggedAt_unique hri hri'
  obtain ⟨rfl, rfl⟩ := hdu u' o' hm'
  obtain ⟨ri1, hri1, hm1⟩ := hu1
  obtain ⟨ri2, hri2, hm2⟩ := hu2
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  obtain ⟨y, z, h1⟩ := hA _ hm1
  obtain ⟨y', z', h2⟩ := hA _ hm2
  have e1 := tuple_inj sig_known rfl (by simp) h1
  have e2 := tuple_inj sig_known rfl (by simp) h2
  simp only [List.cons.injEq, and_true] at e1 e2
  exact ⟨e1.1.trans e2.1.symm, rfl, rfl⟩

theorem hmac_key_inv {x k : Bytes} {tr : ProofTrace} (h : hmac(x, k).Invariant tr) : k.Invariant tr := by
  rw [ehmac] at h; exact ((node_Invariant _ _ _).1 h).1 k (by simp)

theorem aenc_key_inv {u k c o : Bytes} {tr : ProofTrace}
    (h : aenc(⟪u, k, c⟫, pk(o)).Invariant tr) : k.Invariant tr := by
  rw [eaenc, epk] at h
  exact tuple_args_Invariant sig_known rfl (((node_Invariant _ _ _).1 h).1 _ List.mem_cons_self) k (by simp)

theorem sign_key_inv {x u k c o up : Bytes} {tr : ProofTrace}
    (h : sign(⟪x, aenc(⟪u, k, c⟫, pk(o))⟫, up).Invariant tr) :
    k.Invariant tr := by
  rw [esign] at h
  have h1 := ((node_Invariant _ _ _).1 h).1 _ List.mem_cons_self
  exact aenc_key_inv (tuple_args_Invariant sig_known rfl h1 _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## The rules keep the invariant -/

theorem ukReveal_ok : RuleInvF Update_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR Update_key_reveal
  refine ⟨by simp [eventInv_mkInstance, Update_key_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR Update_key_reveal
  obtain ⟨m, ks, hk⟩ := hprems
  have hk := keyL_later hle hk
  have hj := actionAt_of_loggedAt hlog (a := Action.UpdateKeyReveal σ.k) (by simp [Update_key_reveal])
  refine ⟨hk.1, ?_⟩
  rw [hk.2]
  intro trL hL _
  exact .inl ⟨_, actionAt_later hL hj⟩⟩

theorem cdskReveal_ok : RuleInvF cdsk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR cdsk_reveal
  obtain ⟨hI, K, m, ks, hl⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, cdsk_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR cdsk_reveal
  have hj := actionAt_of_loggedAt hlog (a := Action.CDSKReveal σ.k1) (by simp [cdsk_reveal])
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hI, ?_⟩
  rw [labEq_later hle hI hl]
  intro trL hL _
  exact .inl ⟨_, actionAt_later hL hj⟩⟩

theorem mdskReveal_ok : RuleInvF mdsk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR mdsk_reveal
  obtain ⟨hI, K, m, ks, hl⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, mdsk_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR mdsk_reveal
  have hj := actionAt_of_loggedAt hlog (a := Action.MDSKReveal σ.k1) (by simp [mdsk_reveal])
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hI, ?_⟩
  rw [labEq_later hle hI hl]
  intro trL hL _
  exact .inl ⟨_, actionAt_later hL hj⟩⟩

theorem akReveal_ok : RuleInvF authority_symm_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR authority_symm_key_reveal
  refine ⟨by simp [eventInv_mkInstance, authority_symm_key_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR authority_symm_key_reveal
  have hk := keyLU_later hle hprems
  have hj := actionAt_of_loggedAt hlog (a := Action.AuthorityKeyReveal σ.k1) (by simp [authority_symm_key_reveal])
  refine ⟨hk.1, ?_⟩
  rw [hk.2.1]
  intro trL hL _
  exact ⟨_, actionAt_later hL hj⟩⟩

theorem apReveal_ok : RuleInvF authority_asymm_priv_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR authority_asymm_priv_key_reveal⟩

theorem upReveal_ok : RuleInvF user_asymm_priv_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR user_asymm_priv_key_reveal
  refine ⟨by simp [eventInv_mkInstance, user_asymm_priv_key_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR user_asymm_priv_key_reveal
  have hk := keyL_later hle hprems
  have hj := actionAt_of_loggedAt hlog (a := Action.UserPrivateKeyReveal σ.k1) (by simp [user_asymm_priv_key_reveal])
  refine ⟨hk.1, ?_⟩
  rw [hk.2]
  intro trL hL _
  exact ⟨_, actionAt_later hL hj⟩⟩

theorem opReveal_ok : RuleInvF outstation_asymm_priv_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR outstation_asymm_priv_key_reveal
  refine ⟨by simp [eventInv_mkInstance, outstation_asymm_priv_key_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR outstation_asymm_priv_key_reveal
  have hk := keyL_later hle hprems
  have hj := actionAt_of_loggedAt hlog (a := Action.OutstationPrivateKeyReveal σ.k1) (by simp [outstation_asymm_priv_key_reveal])
  refine ⟨hk.1, ?_⟩
  rw [hk.2]
  intro trL hL _
  exact ⟨_, actionAt_later hL hj⟩⟩

theorem authorityKey_ok : RuleInvU Authority_Symm_Key (fun _ _ => (fun v => akLabel v, fun v => akUsage v)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  refine ⟨by simp [eventInv_mkInstance, Authority_Symm_Key, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR Authority_Symm_Key
  exact lift3 hle (hfr 0 (by decide))⟩

theorem countUp_ok : RuleInvF CountUp (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR CountUp
  obtain - := hfr
  refine ⟨by simp [eventInv_mkInstance, CountUp, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR CountUp
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> autoP⟩

theorem a2c_ok : RuleInvF A2_C_AC_Authentication_Challenge (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A2_C_AC_Authentication_Challenge
  obtain ⟨⟨h1, h2, h3, -⟩, h4, -⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A2_C_AC_Authentication_Challenge, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A2_C_AC_Authentication_Challenge
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;> autoP⟩

theorem a2m_ok : RuleInvF A2_M_AC_Authentication_Challenge (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A2_M_AC_Authentication_Challenge
  obtain ⟨⟨h1, h2, -⟩, h4, -⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A2_M_AC_Authentication_Challenge, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A2_M_AC_Authentication_Challenge
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  all_goals first | autoP | (apply wfr_ok; autoP) | (apply wfr_flat; autoP)⟩

/-- A party's `Sourced_UpdateKey` from its update key's invariant. -/
theorem src_of_keyOk {L K meth keys : Bytes} {tr : ProofTrace} (hk : keyOk L K meth keys tr) :
    (meth = pub "Symmetric" → srcOkS L K keys tr) ∧
      (∀ o up, meth = pub "Asymmetric" → keys = ⟪o, up⟫ →
        (upLabel up).IsCorrupt tr.erase ∨ actAt tr.erase (Action.NewUpdateKey L K (pub "Asymmetric") ⟪o, up⟫)) :=
  ⟨hk.2.2.1, fun _ _ hm hk' => (fresh_ne_pair (hk.2.2.2 hm) hk').elim⟩

/-- The session keys of S3: corrupt once revealed, or once the update key is. -/
def s3L (σ : S3_SKC_session_key_change.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => cdLab v σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used, skUsage (pub "control") (linkU σ.uid))
  else if i = 1 then (fun v => mdLab v σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used, skUsage (pub "monitor") (linkU σ.uid))
  else noL

theorem s3_ok : RuleInvF S3_SKC_session_key_change s3L := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S3_SKC_session_key_change
  obtain ⟨⟨h1, h2, -⟩, ⟨po, -, -, -, hpa, hlk, -⟩, ⟨hk, ks, hku, hkr, hkl⟩, h3⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.KSQ (by simp)
  have g0 := hfr 0 (by decide)
  have g1 := hfr 1 (by decide)
  have p0 := (hpos 0 (by decide)).2
  have p2 := (hpos 2 (by decide)).2
  have hL3 : 3 ≤ tr.length := by
    have := freshAt_wellFormed (p2 ▸ Bytes.wellFormed_of_invariant _ _ (hfr 2 (by decide)).1)
    have : tr.length - 3 + 2 < tr.length := this
    omega
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S3_SKC_session_key_change, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨p0.trans (congrArg freshAt (show tr.length - 3 + 0 = tr.length - 3 by omega)), hL3,
        fun l' K' c' m' meth' keys' hm => ?_⟩
      simp [S3_SKC_session_key_change] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro _
      rw [hlk]
      exact src_of_keyOk hk
  goalR S3_SKC_session_key_change
  have g0' := lift3 hle g0
  have g1' := lift3 hle g1
  have hc : keyLU fr[0] (cdLab fr[0] σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used) (skUsage (pub "control") (linkU σ.uid)) tr' := g0'
  have hm : keyLU fr[1] (mdLab fr[1] σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used) (skUsage (pub "monitor") (linkU σ.uid)) tr' := g1'
  have hK := keyOk_later hle hk
  have hn : actAt tr'.erase (Action.NewSKs σ.linkid σ.UK_i_USR_O fr[0] fr[1] σ.update_key_method σ.auth_keys_used) :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> exact ⟨rfl, rfl⟩)⟩
  rw [hlk] at hn
  have hku' := Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hk.1) hle hku
  have hkl' := labEq_later hle hk.1 hkl
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, ⟨?_, hc.1, hm.1, fun _ => ⟨⟨tr.length, by rw [← hlk]; exact actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> exact ⟨rfl,rfl⟩)⟩,
      .inr ⟨hc.2.1,hm.2.1,_,by rw [← hlk]; exact ⟨_,_,_,_,pairing_later (Trace.erase.mono _ _ hle) hpa,pairing_later (Trace.erase.mono _ _ hle) hpa,.inl rfl⟩,hc.2.2,hm.2.2⟩⟩⟩,
    ⟨hc.1, _, _, _, hc.2.1⟩, ⟨hm.1, _, _, _, hm.2.1⟩⟩, ?_⟩
  all_goals first
    | autoP
    | (with_reducible apply tp3) <;> first | autoP | exact senc_sks (by autoP) hc hm hK.1 hku' hkr hkl' hn |
        exact senc_sks_flat (by autoP) hc hm hK.1 hku' hkr hkl' hn⟩

theorem skUsage_inj {d l d' l' : Bytes} (h : skUsage d l = skUsage d' l') : d = d' ∧ l = l' := by
  simp only [skUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem isPub_ne_pair {x a b : Bytes} (hx : isPub x = true) (h : x = ⟪a, b⟫) : False := by
  rw [h, tuple_cons sig_known rfl] at hx
  simp [isPub, bytes_disjoint.lit_node] at hx

theorem t3_t4 {a b c x y z w : Bytes} (h : ⟪a, b, c⟫ = ⟪x, y, z, w⟫) : a = x ∧ b = y ∧ c = ⟪z, w⟫ := by
  have h' : ⟪a, ⟪b, c⟫⟫ = ⟪x, ⟪y, ⟪z, w⟫⟫⟫ := h
  obtain ⟨rfl, h2⟩ := pair_inj h'
  obtain ⟨rfl, h3⟩ := pair_inj h2
  exact ⟨rfl, rfl, h3⟩

/-- A normal reply's message is not an aggressive one's (its `asdu` is public, not a pair). -/
theorem normal_not_agg {a b asdu c ch asdu' : Bytes} (hp : isPub asdu = true)
    (h : ⟪a, b, asdu⟫ = ⟪pub "amode", c, ch, asdu'⟫) : False :=
  isPub_ne_pair hp (t3_t4 h).2.2

theorem agg_not_normal {c ch asdu a b asdu' : Bytes} (hp : isPub asdu' = true)
    (h : ⟪pub "amode", c, ch, asdu⟫ = ⟪a, b, asdu'⟫) : False :=
  isPub_ne_pair hp (t3_t4 h.symm).2.2

theorem ctrl_ne_mon : pub "control" ≠ pub "monitor" := fun h => by
  have := pub_eq_pub.1 h; simp at this

theorem normal_sent {d l0 cc ac asdu k : Bytes} {tr : ExecTrace} (hp : isPub asdu = true)
    (h : asduMac d l0 ⟪cc, ac, asdu⟫ k tr) : sentMac d l0 cc (pub "normal") ⟪cc, ac, asdu⟫ k tr :=
  h.1 cc ac asdu rfl hp

theorem agg_sent {d l0 cc ch asdu k : Bytes} {tr : ExecTrace} (hp : isPub asdu = true)
    (h : asduMac d l0 ⟪pub "amode", cc, ch, asdu⟫ k tr) :
    sentMac d l0 cc (pub "aggressive") ⟪pub "amode", cc, ch, asdu⟫ k tr :=
  h.2 cc ch asdu rfl hp

theorem normal_mac {d l0 cc ac asdu k : Bytes} {tr : ExecTrace} (hp : isPub asdu = true)
    (h : sentMac d l0 cc (pub "normal") ⟪cc, ac, asdu⟫ k tr) : asduMac d l0 ⟪cc, ac, asdu⟫ k tr := by
  refine ⟨fun c ac' asdu' hm _ => ?_, fun c ch asdu' hm _ => (normal_not_agg hp hm).elim⟩
  have ht := tuple_inj sig_known rfl (by simp) hm
  simp only [List.cons.injEq, and_true] at ht
  obtain ⟨rfl, -, -⟩ := ht
  exact h

theorem agg_mac {d l0 cc ch asdu k : Bytes} {tr : ExecTrace}
    (h : sentMac d l0 cc (pub "aggressive") ⟪pub "amode", cc, ch, asdu⟫ k tr) :
    asduMac d l0 ⟪pub "amode", cc, ch, asdu⟫ k tr := by
  refine ⟨fun c ac asdu' hm hp' => (agg_not_normal hp' hm).elim, fun c ch' asdu' hm _ => ?_⟩
  have ht := tuple_inj sig_known rfl (by simp) hm
  simp only [List.cons.injEq, and_true] at ht
  obtain ⟨-, rfl, -, -⟩ := ht
  exact h

/-- A party's session key of a direction: publishable, or of the direction's usage for a link that
    matches the party's. -/
theorem sess_key {tr : ProofTrace} {dir meth keys uk c m k L : Bytes}
    (hdir : (dir = pub "control" ∧ k = c) ∨ (dir = pub "monitor" ∧ k = m))
    (hcI : c.Invariant tr) (hmI : m.Invariant tr) (hso : sessOk meth keys uk c m L tr) :
    k.Publishable tr ∨ ∃ l0, k.usage tr = skUsage dir l0 ∧ linkRel l0 L tr.erase := by
  rcases hso with ⟨hcp, hmp, -⟩ | ⟨-, -, l0, hlm, hcu, hmu⟩
  · rcases hdir with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl hcp
    · exact .inl hmp
  · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcu with hu | hu
      · exact .inr ⟨l0, hu, hlm⟩
      · exact .inl ⟨hcI, hu⟩
    · rcases hmu with hu | hu
      · exact .inr ⟨l0, hu, hlm⟩
      · exact .inl ⟨hmI, hu⟩

/-- A sent reply's MAC is publishable. -/
theorem mac_send {tr tr' : ProofTrace} (hle : tr ≤ tr') {dir k l mm cc u mode a o : Bytes}
    (hkI : k.Invariant tr) (hmm : mm.Invariant tr')
    (hkey : k.Publishable tr ∨ ∃ l0, k.usage tr = skUsage dir l0 ∧ linkRel l0 l tr.erase)
    (hpa : pairing l a u o tr.erase)
    (hlog : actAt tr'.erase (Action.SentASDU l ⟪cc, u, hmac(mm, k)⟫ mode dir))
    (hsh : ∀ l0, sentMac dir l0 cc mode mm k tr'.erase → asduMac dir l0 mm k tr'.erase) :
    hmac(mm, k).Publishable tr' := by
  have he := Trace.erase.mono _ _ hle
  refine hmac_pub' hmm (Bytes.Invariant.mono_fast _ _ _ hle hkI) ?_
  rcases hkey with hp | ⟨l0, hu, hlm⟩
  · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle hp)
  · have hu' : k.usage tr' = skUsage dir l0 :=
      (Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hkI)).symm.trans hu
    refine .inl ⟨fun K l' keys' h => (uk_ne_sk (h.symm.trans hu')).elim, fun d l' h => ?_⟩
    obtain ⟨rfl, rfl⟩ := skUsage_inj (hu'.symm.trans h)
    exact hsh l0 ⟨l, u, a, o, hlog, linkRel_later he hlm, pairing_later he hpa⟩

/-- A received reply: its key is corrupt, or its MAC names a sent reply. -/
theorem recv_key {tr : ProofTrace} {dir meth keys uk c m k L cc u mm mode a o : Bytes}
    (hdir : (dir = pub "control" ∧ k = c) ∨ (dir = pub "monitor" ∧ k = m))
    (hcI : c.Invariant tr) (hmI : m.Invariant tr) (hso : sessOk meth keys uk c m L tr)
    (hpa : pairing L a u o tr.erase) (hmp : hmac(mm, k).Publishable tr)
    (hsh : ∀ l0, asduMac dir l0 mm k tr.erase → sentMac dir l0 cc mode mm k tr.erase) :
    keyBad dir meth keys uk c m tr.erase ∨ (keyLab dir meth keys k uk tr ∧ ∃ cc' u' mm' l0 a' o',
      ⟪cc, u, hmac(mm, k)⟫ = ⟪cc', u', hmac(mm', k)⟫ ∧ pairing L a' u' o' tr.erase ∧
        k.usage tr = skUsage dir l0 ∧ linkRel l0 L tr.erase ∧ sentMac dir l0 cc' mode mm' k tr.erase) := by
  rcases hso with ⟨-, -, hc⟩ | ⟨hcl, hml, l0, hlm, hcu, hmu⟩
  · exact .inl (.inl hc)
  have hkl : keyLab dir meth keys k uk tr ∧ k.HasUsage (skUsage dir l0) tr ∧
      ((k.label tr).IsCorrupt tr.erase → keyBad dir meth keys uk c m tr.erase) := by
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨fun _ => hcl, fun h => (ctrl_ne_mon h).elim⟩, hcu, fun h => ?_⟩
      rw [hcl] at h
      rcases h with ⟨j, hj⟩ | hu
      · exact .inr (.inl ⟨rfl, j, hj⟩)
      · exact .inl hu
    · refine ⟨⟨fun h => (ctrl_ne_mon h.symm).elim, fun _ => hml⟩, hmu, fun h => ?_⟩
      rw [hml] at h
      rcases h with ⟨j, hj⟩ | hu
      · exact .inr (.inr ⟨rfl, j, hj⟩)
      · exact .inl hu
  obtain ⟨hkl, hku, hbad⟩ := hkl
  rcases hmac_inv hmp with hmac | hkp
  · rcases hku with hu | hu
    · exact .inr ⟨hkl, cc, u, mm, l0, a, o, rfl, hpa, hu, hlm, hsh l0 (hmac.2 dir l0 hu)⟩
    · exact .inl (hbad (corrupt_of_canFlow hu))
  · exact .inl (hbad (corrupt_of_canFlow hkp.2))

theorem s4_ok : RuleInvF S4_SKS_session_key_status (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S4_SKS_session_key_status
  obtain ⟨⟨h1, h2, h3, -⟩, h4, h5, ⟨up, -, -, -, -, hlk, -⟩, ⟨hk, hok⟩, hIn⟩ := hprems
  have hm := tuple_args_publishable sig_known rfl h3 (by simp) σ.mCSQ (by simp)
  have hsenc := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hmI', hsm⟩ := mdsk_ok hsenc hk.1 hk.2.1
  rw [esenc] at hsenc
  have hmI := (senc_inv hsenc).1
  have hcI := tuple_args_Invariant sig_known rfl hmI σ.CDSK_j_USR_O (by simp)
  have hSI := inv_of_pub hIn
  have hsrc : (ukLab σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used).IsCorrupt tr.erase ∨ ∃ l',
      linkRel l' σ.linkid tr.erase ∧
      actAt tr.erase (Action.NewSKs l' σ.UK_i_USR_O σ.CDSK_j_USR_O σ.MDSK_j_USR_O σ.update_key_method σ.auth_keys_used) ∧
      σ.CDSK_j_USR_O.WellFormed tr ∧ σ.MDSK_j_USR_O.WellFormed tr ∧
      σ.CDSK_j_USR_O.label tr = cdLab σ.CDSK_j_USR_O σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used ∧
      σ.MDSK_j_USR_O.label tr = mdLab σ.MDSK_j_USR_O σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used := by
    rcases hok with hc | ⟨l', ks, hku, hkr, hkl, hlr⟩
    · exact .inl hc.2
    rcases (senc_inv hsenc).2 with ⟨-, hep⟩ | ⟨-, hKp⟩
    · rcases hku with hu | hu
      · rw [hu] at hep
        obtain ⟨-, -, -, -, keys', hr', hn, hcl, hml⟩ := hep.2.2 _ _ _ _ rfl _ _ _ rfl
        obtain rfl := keysRel_fun hr' hkr
        rw [← hlk] at hlr
        exact .inr ⟨l', hlr, hn, Bytes.wellFormed_of_invariant _ _ hcI,
          Bytes.wellFormed_of_invariant _ _ hmI', hcl, hml⟩
      · exact .inl (by have := corrupt_of_canFlow hu; rwa [hkl] at this)
    · exact .inl (by have := corrupt_of_canFlow hKp.2; rwa [hkl] at this)
  have hso : sessOk σ.update_key_method σ.auth_keys_used σ.UK_i_USR_O σ.CDSK_j_USR_O σ.MDSK_j_USR_O σ.linkid tr := by
    have corruptCase (available : σ.UK_i_USR_O.Publishable tr) (bad : (ukLab σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used).IsCorrupt tr.erase) :
        sessOk σ.update_key_method σ.auth_keys_used σ.UK_i_USR_O σ.CDSK_j_USR_O σ.MDSK_j_USR_O σ.linkid tr := by
      obtain ⟨plainI,enc⟩ := senc_inv hsenc
      have plain := enc.elim (fun h => (show _ from And.intro plainI (Label.canFlow_trans _ _ _ _ h.1 available.2))) And.left
      exact .inl ⟨tuple_args_publishable sig_known rfl plain (by simp) _ (by simp),
        tuple_args_publishable sig_known rfl plain (by simp) _ (by simp),bad⟩
    rcases hok with ⟨hp,bad⟩ | ⟨l,ks,hu,rel,label,links⟩
    · exact corruptCase hp bad
    rcases (senc_inv hsenc).2 with ⟨_,honest⟩ | ⟨_,hp⟩
    · rcases hu with hu | hp
      · rw [hu] at honest
        obtain ⟨_,hm,_,hc,keys,rel',_,cl,ml⟩ := honest.2.2 _ _ _ _ rfl _ _ _ rfl
        obtain rfl := keysRel_fun rel' rel
        rw [← hlk] at links
        exact .inr ⟨cl,ml,l,links,hc,hm⟩
      · exact corruptCase ⟨hk.1,hp⟩ (label ▸ corrupt_of_canFlow hp)
    · exact corruptCase hp (label ▸ corrupt_of_canFlow hp.2)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S4_SKS_session_key_status, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    intro _
    rw [hlk]
    exact src_of_keyOk hk
  goalR S4_SKS_session_key_status
  have hsencN : ∀ x y : Bytes, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫⟫,
      σ.UK_i_USR_O) ≠ ⟪x, y⟫ := by
    intro x y h
    rw [esenc, tuple_cons sig_known rfl] at h
    exact absurd (node_inj h).1 (by decide)
  have hsencP : isPub (senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫⟫,
      σ.UK_i_USR_O)) = false := by
    rw [esenc]; simp [isPub, bytes_disjoint.lit_node]
  have hmacS : (hmac(⟪σ.KSQ, σ.USR, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫⟫, σ.UK_i_USR_O)⟫, σ.MDSK_j_USR_O)).Publishable tr' := by
    apply hmac_pub (inv_of_pub (Bytes.Publishable.mono_fast _ _ _ hle hIn)) (Bytes.Invariant.mono_fast _ _ _ hle hmI') (skOk_later hle hmI' hsm)
    intro d l
    refine ⟨fun c ac asdu hm' hp => ?_, fun c ch asdu hm' _ => ?_⟩
    · have ht := tuple_inj sig_known rfl (by simp) hm'
      simp only [List.cons.injEq, and_true] at ht
      exact Bool.noConfusion (hsencP.symm.trans ((congrArg isPub ht.2.2).trans hp))
    · exact (hsencN _ _ (t3_t4 hm').2.2).elim
  have hmacFlat : (hmac(⟪σ.KSQ, σ.USR, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫, σ.UK_i_USR_O)⟫, σ.MDSK_j_USR_O)).Publishable tr' := hmacS
  have hsk : sessKeysOk (linkO σ.oid) (pub "OK") σ.CDSK_j_USR_O σ.MDSK_j_USR_O σ.UK_i_USR_O σ.update_key_method σ.auth_keys_used tr' := by
    refine ⟨pub_publishable _ _,Bytes.Invariant.mono_fast _ _ _ hle hcI,Bytes.Invariant.mono_fast _ _ _ hle hmI',fun _ => ?_⟩
    rw [← hlk]
    exact ⟨⟨tr.length,actionAt_of_loggedAt hlog (by simp [S4_SKS_session_key_status])⟩,sessOk_later hle hcI hmI' hso⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, hsk⟩, ?_⟩
  all_goals first | autoP | autoI⟩

theorem u2_ok : RuleInvF U2_UKCRp_Key_Change_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U2_UKCRp_Key_Change_Reply
  obtain - := hprems
  refine ⟨by simp [eventInv_mkInstance, U2_UKCRp_Key_Change_Reply, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR U2_UKCRp_Key_Change_Reply
  refine ⟨?_, ?_⟩ <;> autoP⟩

def u3sL (σ : U3_U4_U5_new_update_key_symmetric_mode.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=
  if i = 1 then (fun v => ukLab v (pub "Symmetric") σ.AK, fun v => ukUsage v σ.linkid (pub "Symmetric") σ.AK)
  else (fun _ => Label.pub, fun _ => Usage.nothing)

theorem u3s_ok : RuleInvU U3_U4_U5_new_update_key_symmetric_mode u3sL := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U3_U4_U5_new_update_key_symmetric_mode
  obtain ⟨⟨h1, h2, -⟩, ⟨po, hpo, -, hak, hpa, hlk, -, hop⟩, -, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl hIn (by simp) σ.KSQ (by simp)
  have hb := tuple_args_publishable sig_known rfl hIn (by simp) σ.CD_b (by simp)
  have g1 := hfr 1 (by decide)
  have hl1 : fr[1].label tr = ukLab fr[1] (pub "Symmetric") σ.AK := g1.2.1
  have hu1 : fr[1].HasUsage (ukUsage fr[1] σ.linkid (pub "Symmetric") σ.AK) tr := g1.2.2
  have hAK : isFresh σ.AK = true := by simp only [hwf]
  have hUSR : isPub σ.USR = true := by simp only [hwf]
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [U3_U4_U5_new_update_key_symmetric_mode, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨g1.1, fun _ => hl1, fun _ _ _ hm => absurd hm (pub_ne (by decide)), hu1, .inr (.inl ⟨rfl, hAK⟩)⟩
    · trivial
  goalR U3_U4_U5_new_update_key_symmetric_mode
  have he := Trace.erase.mono _ _ hle
  have g1' := lift3 hle g1
  have hU : keyL fr[1] (ukLab fr[1] (pub "Symmetric") σ.AK) tr' := ⟨g1'.1, g1'.2.1⟩
  have hus : fr[1].HasUsage (ukUsage fr[1] σ.linkid (pub "Symmetric") σ.AK) tr' := g1'.2.2
  have hn : actAt tr'.erase (Action.NewUpdateKey σ.linkid fr[1] (pub "Symmetric") σ.AK) :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [U3_U4_U5_new_update_key_symmetric_mode] <;> rfl)⟩
  have hpa' := pairing_later he hpa
  have f0 : fr[0].Publishable tr' := fresh_pub (lift3 hle (hfr 0 (by decide)))
  have ha' := keyLU_later hle hak
  have hmac : hmac(⟪σ.OSID, fr[0], σ.CD_b, σ.KSQ⟫, fr[1]).Publishable tr' := by
    refine hmac_pub' (inv_of_pub (by autoP)) hU.1 ?_
    rcases hus with hu | hu
    · refine .inl ⟨fun K l keys h x y z w hm => ?_,fun d l h => (uk_ne_sk (hu.symm.trans h)).elim⟩
      obtain ⟨-, rfl, -, -⟩ := ukUsage_inj (hu.symm.trans h)
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      exact ⟨σ.AK, σ.USR, σ.OSID, hpa', .inl this.1.symm⟩
    · exact .inr ⟨hU.1, hu⟩
  have hkcc : kccOk (linkU σ.uid) (hmac(⟪σ.OSID, fr[0], σ.CD_b, σ.KSQ⟫, fr[1])) tr' := by
    refine ⟨hmac.1, fun x K hx => ?_, fun x usr K cdb o up hx => ?_⟩
    · obtain ⟨-, rfl⟩ := hmac_inj hx
      rw [← hlk]
      exact ⟨hU.1, σ.AK, σ.USR, σ.OSID, hpa', hn, hus, hU.2⟩
    · rw [ehmac, esign] at hx
      exact absurd (node_inj hx).1 (by decide)
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, ⟨?_, ?_, hkcc⟩, _, _, hU⟩, ?_⟩
  · autoP
  · autoP
  · autoP
  · autoP
  · exact tp3 f0 (tp3 (by autoP) (by autoP) (senc_uk hUSR hU hus hpa' hn (by autoP) ha')) hmac⟩

def u3aL (σ : U3_U4_U5_new_update_key_asymmetric_mode.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=
  if i = 1 then (fun v => ukLab v (pub "Asymmetric") σ.outstation_priv_key,
    fun v => ukUsage v σ.linkid (pub "Asymmetric") ⟪σ.outstation_priv_key, σ.user_priv_key⟫)
  else (fun _ => Label.pub, fun _ => Usage.nothing)

theorem u3a_ok : RuleInvU U3_U4_U5_new_update_key_asymmetric_mode u3aL := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U3_U4_U5_new_update_key_asymmetric_mode
  obtain ⟨⟨h1, h2, -⟩, ⟨po, hpo, -, hak, hpa, hlk, hup, hop, hbo⟩, hIn⟩ := hprems
  obtain rfl : σ.outstation_priv_key = po := pk_inj hpo
  have hUPK : isFresh σ.user_priv_key = true := by simp only [hwf]
  have hq := tuple_args_publishable sig_known rfl hIn (by simp) σ.KSQ (by simp)
  have hb := tuple_args_publishable sig_known rfl hIn (by simp) σ.CD_b (by simp)
  have g1 := hfr 1 (by decide)
  have hf1 := hpos 1 (by decide)
  have hl1 : fr[1].label tr = ukLab fr[1] (pub "Asymmetric") σ.outstation_priv_key := g1.2.1
  have hu1 : fr[1].HasUsage (ukUsage fr[1] σ.linkid (pub "Asymmetric") ⟪σ.outstation_priv_key, σ.user_priv_key⟫) tr :=
    g1.2.2
  have hL2 : 2 ≤ tr.length := by
    have := freshAt_wellFormed (hf1.2 ▸ Bytes.wellFormed_of_invariant _ _ g1.1)
    have : tr.length - 2 + 1 < tr.length := this
    omega
  have hpos' : 0 < tr.length := by omega
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [U3_U4_U5_new_update_key_asymmetric_mode, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨g1.1, fun hne => (hne rfl).elim, fun o' up hk _ => ?_, hu1, .inr (.inr ⟨rfl, ?_, hpos', ?_⟩)⟩
      · obtain ⟨rfl, -⟩ := pair_inj hk
        exact hl1
      · exact hf1.2.trans (congrArg freshAt (show tr.length - 2 + 1 = tr.length - 1 by omega))
      · intro l' uk' m' k' hm
        simp [U3_U4_U5_new_update_key_asymmetric_mode] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        exact ⟨rfl, rfl, rfl, rfl⟩
    · trivial
    · trivial
  goalR U3_U4_U5_new_update_key_asymmetric_mode
  have he := Trace.erase.mono _ _ hle
  have g1' := lift3 hle g1
  have hU : keyL fr[1] (ukLab fr[1] (pub "Asymmetric") σ.outstation_priv_key) tr' := ⟨g1'.1, g1'.2.1⟩
  have hus := g1'.2.2
  have hn : actAt tr'.erase (Action.NewUpdateKey σ.linkid fr[1] (pub "Asymmetric")
      ⟪σ.outstation_priv_key, σ.user_priv_key⟫) :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [U3_U4_U5_new_update_key_asymmetric_mode] <;> rfl)⟩
  have f0 : fr[0].Publishable tr' := fresh_pub (lift3 hle (hfr 0 (by decide)))
  have hop' := keyLU_later hle hop
  have hup' := keyLU_later hle hup
  have hae := aenc_uk (usr := σ.USR) (cd := σ.CD_b) (by autoP) hU hus (by autoP) hop' hbo hn
  have hsg : sign(⟪⟪σ.OSID, fr[0], σ.CD_b, σ.KSQ⟫,
      aenc(⟪σ.USR, fr[1], σ.CD_b⟫, pk(σ.outstation_priv_key))⟫,
      σ.user_priv_key).Publishable tr' := by
    rw [esign]
    refine sign_publishable (inv_of_pub (tp2 (by autoP) hae)) hup'.1 ?_
    rcases hup'.2.2 with hu | hu
    · refine .inl ⟨?_, fun o ho => (fresh_ne_pk hUPK ho).elim⟩
      rw [hu]
      intro up l h x usr uk cdb o hm
      obtain ⟨rfl, rfl⟩ := upUsage_inj h
      obtain ⟨-, hm2⟩ := pair_inj hm
      rw [eaenc, eaenc, epk, epk] at hm2
      have h3 := (node_inj hm2).2
      simp only [List.cons.injEq, and_true] at h3
      obtain ⟨hm3, hpk⟩ := h3
      have := tuple_inj sig_known rfl (by simp) hm3
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, -⟩ := this
      obtain rfl : σ.outstation_priv_key = o := by simpa using (node_inj hpk).2
      exact hn
    · exact .inr ⟨hup'.1, hu⟩
  have hkcc : kccOk (linkU σ.uid) (sign(⟪⟪σ.OSID, fr[0], σ.CD_b, σ.KSQ⟫,
      aenc(⟪σ.USR, fr[1], σ.CD_b⟫, pk(σ.outstation_priv_key))⟫, σ.user_priv_key)) tr' := by
    refine ⟨hsg.1, fun x K hx => ?_, fun x usr K cdb o up hx => ?_⟩
    · rw [ehmac, esign] at hx
      exact absurd (node_inj hx).1 (by decide)
    · rw [esign, esign] at hx
      have h1 := (node_inj hx).2
      simp only [List.cons.injEq, and_true] at h1
      obtain ⟨hm, rfl⟩ := h1
      obtain ⟨-, hm2⟩ := pair_inj hm
      rw [eaenc, eaenc, epk, epk] at hm2
      have h3 := (node_inj hm2).2
      simp only [List.cons.injEq, and_true] at h3
      obtain ⟨hm3, hpk⟩ := h3
      have := tuple_inj sig_known rfl (by simp) hm3
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, -⟩ := this
      obtain rfl : σ.outstation_priv_key = o := by simpa using (node_inj hpk).2
      rw [← hlk]
      exact ⟨hU.1, hn, hus, hU.2⟩
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, ⟨?_, ?_, hkcc⟩, _, _, hU⟩, ?_⟩
  · autoP
  · autoP
  · autoP
  · autoP
  · exact tp3 f0 (tp3 (by autoP) (by autoP) hae) hsg⟩

theorem s5_ok : RuleInvF S5_receive_SKS_confirmation (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S5_receive_SKS_confirmation
  obtain ⟨⟨h1, h2, -⟩, h3, -, h4⟩ := hprems
  have hc := tuple_args_publishable sig_known rfl h1 (by simp) σ.cCSQ (by simp)
  have hm := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  refine ⟨by simp [eventInv_mkInstance, S5_receive_SKS_confirmation, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR S5_receive_SKS_confirmation
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

def initL (_σ : Initial_key_pre_distribution.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=
  if i = 0 then (fun v => ukLab v (pub "Initial") (pub "usb_stick"),
    fun v => ukUsage v (shiftFresh v 7) (pub "Initial") (pub "usb_stick"))
  else if i = 8 then (fun v => upLabel v, fun v => upUsage v (backFresh v 1))
  else if i = 9 then (fun v => opLabel v, fun v => opUsage v) else (fun _ => Label.pub, fun _ => Usage.nothing)

theorem init_ok : RuleInvU Initial_key_pre_distribution initL := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR Initial_key_pre_distribution
  have g0 := hfr 0 (by decide)
  have p0 := (hpos 0 (by decide)).2
  have p1 := (hpos 1 (by decide)).2
  have p2 := (hpos 2 (by decide)).2
  have p7 := (hpos 7 (by decide)).2
  have p8 := (hpos 8 (by decide)).2
  have p9 := (hpos 9 (by decide)).2
  have hL : 10 ≤ tr.length := by
    have := freshAt_wellFormed (p9 ▸ Bytes.wellFormed_of_invariant _ _ (hfr 9 (by decide)).1)
    have : tr.length - 10 + 9 < tr.length := this
    omega
  have hl0 : fr[0].label tr = ukLab fr[0] (pub "Initial") (pub "usb_stick") := g0.2.1
  have hsh : shiftFresh fr[0] 7 = fr[7] :=
    (congrArg (shiftFresh · 7) p0).trans ((shiftFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 10 + 0 + 7 = tr.length - 10 + 7 by omega)).trans p7.symm))
  have hu0 : fr[0].HasUsage (ukUsage fr[0] fr[7] (pub "Initial") (pub "usb_stick")) tr := by
    have h := g0.2.2
    have : fr[0].HasUsage (ukUsage fr[0] (shiftFresh fr[0] 7) (pub "Initial") (pub "usb_stick")) tr := h
    rw [hsh] at this
    exact this
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Initial_key_pre_distribution, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨hL, fun x y hm => by simp [Initial_key_pre_distribution] at hm; exact hm, σ.AK, fun x hm => ?_⟩
      simp [Initial_key_pre_distribution] at hm
      rcases hm with rfl | rfl
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    · exact ⟨g0.1, fun _ => hl0, fun _ _ _ hm => absurd hm (pub_ne (by decide)), hu0, .inl ⟨rfl, rfl⟩⟩
  goalR Initial_key_pre_distribution
  have he := Trace.erase.mono _ _ hle
  have hlink : fr[7] = freshAt (tr.length - 3) :=
    p7.trans (congrArg freshAt (show tr.length - 10 + 7 = tr.length - 3 by omega))
  have hpa : pairing fr[7] σ.AK σ.USR σ.OUTSTATION tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [Initial_key_pre_distribution]),
      actionAt_of_loggedAt hlog (by simp [Initial_key_pre_distribution]), hlink⟩
  have hu6 : linkU fr[1] = fr[7] :=
    (congrArg (shiftFresh · 6) p1).trans ((shiftFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 10 + 1 + 6 = tr.length - 10 + 7 by omega)).trans p7.symm))
  have ho5 : linkO fr[2] = fr[7] :=
    (congrArg (shiftFresh · 5) p2).trans ((shiftFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 10 + 2 + 5 = tr.length - 10 + 7 by omega)).trans p7.symm))
  have hb8 : backFresh fr[8] 1 = fr[7] :=
    (congrArg (backFresh · 1) p8).trans ((backFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 10 + 8 - 1 = tr.length - 10 + 7 by omega)).trans p7.symm))
  have hb9 : backFresh fr[9] 2 = fr[7] :=
    (congrArg (backFresh · 2) p9).trans ((backFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 10 + 9 - 2 = tr.length - 10 + 7 by omega)).trans p7.symm))
  have g0' := lift3 hle g0
  have hU : keyL fr[0] (ukLab fr[0] (pub "Initial") (pub "usb_stick")) tr' := ⟨g0'.1, g0'.2.1⟩
  have hus0 : fr[0].HasUsage (ukUsage fr[0] fr[7] (pub "Initial") (pub "usb_stick")) tr' :=
    Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ g0.1) hle hu0
  have g8 := lift3 hle (hfr 8 (by decide))
  have g9 := lift3 hle (hfr 9 (by decide))
  have hup : keyLU fr[8] (upLabel fr[8]) (upUsage fr[8] fr[7]) tr' := by
    refine ⟨g8.1, g8.2.1, ?_⟩
    have : fr[8].HasUsage (upUsage fr[8] (backFresh fr[8] 1)) tr' := g8.2.2
    rw [hb8] at this
    exact this
  have hop : keyLU fr[9] (opLabel fr[9]) (opUsage fr[9]) tr' := g9
  have ha' := keyLU_later hle hprems
  have hkU : keyOk (linkU fr[1]) fr[0] (pub "Initial") (pub "usb_stick") tr' :=
    ⟨hU.1, .inr ⟨_, _, _, hus0⟩, fun h => absurd h (pub_ne (by decide)), fun h => absurd h (pub_ne (by decide))⟩
  have hkO : keyOk (linkO fr[2]) fr[0] (pub "Initial") (pub "usb_stick") tr' :=
    ⟨hU.1, .inr ⟨_, _, _, hus0⟩, fun h => absurd h (pub_ne (by decide)), fun h => absurd h (pub_ne (by decide))⟩
  have hrI : keysRel (pub "Initial") (pub "usb_stick") (pub "usb_stick") :=
    ⟨fun h => absurd h (pub_ne (by decide)), fun _ => rfl⟩
  have hoU : ownKey (linkU fr[1]) fr[0] (pub "Initial") (pub "usb_stick") tr' :=
    ⟨_, by rw [hu6]; exact hus0, hrI, hU.2⟩
  have hoO : outKey (linkO fr[2]) fr[0] (pub "Initial") (pub "usb_stick") tr' :=
    .inr ⟨fr[7], _, hus0, hrI, hU.2, by rw [ho5]; exact ⟨σ.AK, σ.USR, σ.OUTSTATION, σ.OUTSTATION, hpa, hpa, .inl rfl⟩⟩
  refine ⟨⟨?_, ?_, wfr_pub⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨fr[9], rfl, ha', hpa, hu6.symm, hup, hop, hb9⟩,
    ⟨fr[8], rfl, ha', hpa, ho5.symm, hup, hop, hb9⟩, ⟨hkU, hoU⟩, ⟨hkO, hoO⟩, ⟨?_, ?_, ?_, fun h => (pub_ne (by decide) h).elim⟩,
    ⟨?_, ?_, ?_, fun h => (pub_ne (by decide) h).elim⟩, ?_, ?_, ?_, ⟨_, _, hU⟩, ⟨hup.1, hup.2.1⟩, ⟨hop.1, hop.2.1⟩⟩
  all_goals first | autoP | autoI⟩

theorem s1_ok : RuleInvF S1_SKSR_session_key_status_request (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S1_SKSR_session_key_status_request
  obtain ⟨⟨h1, h2, -⟩, -⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, S1_SKSR_session_key_status_request, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR S1_SKSR_session_key_status_request
  refine ⟨⟨?_, ?_, wfr_pub⟩, ?_⟩ <;> autoP⟩

theorem s2_ok : RuleInvF S2_SKS_session_key_status (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S2_SKS_session_key_status
  obtain ⟨⟨h1, h2, h3, -⟩, -, -, ⟨h4, -, -⟩, h5⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, S2_SKS_session_key_status, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR S2_SKS_session_key_status
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;> autoP⟩

theorem a3c_ok : RuleInvF A3_C_AR_Authentication_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Reply
  obtain ⟨⟨h1, h2, -⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, h5⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h5 (by simp) σ.CSQ (by simp)
  obtain ⟨-, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.CDSK_j_USR_O) (dir := pub "control") (.inl ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_C_AR_Authentication_Reply, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨_, _, _, _, rfl, hcI, .inl ⟨rfl, _, _, rfl, hA⟩, hkey⟩
  goalR A3_C_AR_Authentication_Reply
  have hmac : (hmac(⟪σ.CSQ, ⟪σ.CSQ, σ.USR, σ.CD⟫, σ.ASDU⟫, σ.CDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hcI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_C_AR_Authentication_Reply])⟩ (fun _ h => normal_mac hA h)
  refine ⟨⟨⟨?_, ?_, wfr_pub⟩, ⟨?_, ?_⟩⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a3cAgg_ok : RuleInvF A3_C_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Aggressive
  obtain ⟨⟨h1, h2, -⟩, ⟨hi,hc⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h1 (by simp) σ.cCSQ (by simp)
  obtain ⟨-, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.CDSK_j_USR_O) (dir := pub "control") (.inl ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_C_AR_Authentication_Aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨_, _, _, _, rfl, hcI, .inr ⟨rfl, _, _, rfl, hA⟩, hkey⟩
  goalR A3_C_AR_Authentication_Aggressive
  have hmac : (hmac(⟪pub "amode", h(σ.cCSQ), ⟪σ.CSQ,σ.USR,σ.CD⟫, σ.ASDU⟫, σ.CDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hcI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_C_AR_Authentication_Aggressive])⟩ (fun _ h => agg_mac h)
  refine ⟨⟨?_, ?_, wfr_pub⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a4c_ok : RuleInvF A4_receive_C_AC_of_ASDU (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_receive_C_AC_of_ASDU
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, h4⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, hIn⟩ := hprems
  obtain ⟨hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_receive_C_AC_of_ASDU, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.UK_i_USR_O, σ.update_key_method, σ.auth_keys_used, by simp [A4_receive_C_AC_of_ASDU], σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => normal_sent hA h)⟩
  goalR A4_receive_C_AC_of_ASDU
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a4cIdle_ok : RuleInvF A4_idle_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_idle_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, h4, ⟨-, hcI, hmI, hsk⟩, ⟨_, _, _, _, hpa, hlk, _⟩, h5, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  obtain ⟨hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_idle_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.UK_i_USR_O, σ.update_key_method, σ.auth_keys_used, by simp [A4_idle_receive_C_AC_aggressive], σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
  goalR A4_idle_receive_C_AC_aggressive
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a4cWait_ok : RuleInvF A4_waiting_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, -⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, h5, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  have ha := tuple_tail_pub h2
  obtain ⟨hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_waiting_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.UK_i_USR_O, σ.update_key_method, σ.auth_keys_used, by simp [A4_waiting_receive_C_AC_aggressive], σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
  goalR A4_waiting_receive_C_AC_aggressive
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem aOutTimeout_ok : RuleInvF A_OutstationWaitForReply_TimeoutorError (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A_OutstationWaitForReply_TimeoutorError
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, h4⟩⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A_OutstationWaitForReply_TimeoutorError, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A_OutstationWaitForReply_TimeoutorError
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a3m_ok : RuleInvF A3_M_AR_Authentication_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_M_AR_Authentication_Reply
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, h6⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h6 (by simp) σ.CSQ (by simp)
  obtain ⟨-, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_M_AR_Authentication_Reply, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨_, _, _, _, rfl, hmI, .inl ⟨rfl, _, _, rfl, hA⟩, hkey⟩
  goalR A3_M_AR_Authentication_Reply
  have hmac : (hmac(⟪σ.CSQ, ⟪σ.CSQ, σ.USR, σ.CD⟫, σ.ASDU⟫, σ.MDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hmI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_M_AR_Authentication_Reply])⟩ (fun _ h => normal_mac hA h)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a3mAgg_ok : RuleInvF A3_M_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_M_AR_Authentication_Aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨hi,hc⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.mCSQ (by simp)
  obtain ⟨-, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_M_AR_Authentication_Aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨_, _, _, _, rfl, hmI, .inr ⟨rfl, _, _, rfl, hA⟩, hkey⟩
  goalR A3_M_AR_Authentication_Aggressive
  have hmac : (hmac(⟪pub "amode", h(σ.mCSQ), ⟪σ.CSQ,σ.USR,σ.CD⟫, σ.ASDU⟫, σ.MDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hmI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_M_AR_Authentication_Aggressive])⟩ (fun _ h => agg_mac h)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a4m_ok : RuleInvF A4_receive_M_AC_of_ASDU (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_receive_M_AC_of_ASDU
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, h3⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, hIn⟩ := hprems
  obtain ⟨hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_receive_M_AC_of_ASDU, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.UK_i_USR_O, σ.update_key_method, σ.auth_keys_used, by simp [A4_receive_M_AC_of_ASDU], σ.MDSK_j_USR_O, hUK, hmI,
        .inr ⟨rfl, rfl⟩,
        recv_key (.inr ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => normal_sent hA h)⟩
  goalR A4_receive_M_AC_of_ASDU
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem a4mIdle_ok : RuleInvF A4_idle_receive_M_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_idle_receive_M_AC_aggressive
  obtain ⟨⟨h1, h2, -⟩, h3, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, h4, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.mChal (by simp)
  obtain ⟨hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_idle_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.UK_i_USR_O, σ.update_key_method, σ.auth_keys_used, by simp [A4_idle_receive_M_AC_aggressive], σ.MDSK_j_USR_O, hUK, hmI,
        .inr ⟨rfl, rfl⟩,
        recv_key (.inr ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
  goalR A4_idle_receive_M_AC_aggressive
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem a4mWait_ok : RuleInvF A4_waiting_receive_M_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_M_AC_aggressive
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, -⟩, ⟨_, _, _, _, hpa, hlk, _⟩, ⟨-, hcI, hmI, hsk⟩, h4, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.mChal (by simp)
  obtain ⟨hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_waiting_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    repeat' first | (rcases ha with rfl | ha) | subst ha
    all_goals try trivial
    exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.UK_i_USR_O, σ.update_key_method, σ.auth_keys_used, by simp [A4_waiting_receive_M_AC_aggressive], σ.MDSK_j_USR_O, hUK, hmI,
        .inr ⟨rfl, rfl⟩,
        recv_key (.inr ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
  goalR A4_waiting_receive_M_AC_aggressive
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem aUserTimeout_ok : RuleInvF A_UserWaitForReply_Timeout (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A_UserWaitForReply_Timeout
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, h3⟩⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A_UserWaitForReply_Timeout, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A_UserWaitForReply_Timeout
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem u6s_ok : RuleInvF U6_UKCC_Update_Key_Change_Confirmation (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf hinv hfr hpos _ hprems
  unfoldR U6_UKCC_Update_Key_Change_Confirmation
  obtain ⟨⟨h1, h2, h3, -⟩, h4, ⟨up, -, -, hak, hpa, hlk, -, -⟩, h5, hIn⟩ := hprems
  have hukc := tuple_args_publishable sig_known rfl hIn (by simp) _ List.mem_cons_self
  have hmacu := tuple_args_publishable sig_known rfl hIn (by simp) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsenc := tuple_args_publishable sig_known rfl hukc (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hUI, hUs⟩ := uk_received hsenc hak
  have hokS : outKey σ.linkid σ.UK_i_USR_O (pub "Symmetric") σ.AK tr := by
    rcases hUs with ⟨hp, hc⟩ | ⟨l, o, hU, hus, hpl, hn⟩
    · exact .inl ⟨hp,hc⟩
    rcases hmac_inv hmacu with hm | hkp
    · rcases hus with hus' | hus'
      · obtain ⟨a, u, o', hp', ho'⟩ := hm.1 _ _ _ hus' _ _ _ _ rfl
        obtain ⟨rfl, rfl, rfl⟩ := pairing_fun hinv hpl hp'
        exact .inr ⟨l, σ.AK, .inl hus', ⟨fun h => absurd h (pub_ne (by decide)), fun _ => rfl⟩, hU.2,
          σ.AK, σ.USR, o, σ.OSID, hpl, hpa, ho'⟩
      · exact .inl ⟨⟨hU.1,hus'⟩,by have := corrupt_of_canFlow hus'; rwa [hU.2] at this⟩
    · exact .inl ⟨hkp,by have := corrupt_of_canFlow hkp.2; rwa [hU.2] at this⟩
  have hsrc : srcOkS σ.linkid σ.UK_i_USR_O σ.AK tr := by
    rcases hUs with ⟨hp, hc⟩ | ⟨l, o, hU, hus, hpl, hn⟩
    · exact .inl hc
    rcases hmac_inv hmacu with hm | hkp
    · rcases hus with hus | hus
      · obtain ⟨a, u, o', hp', ho'⟩ := hm.1 _ _ _ hus _ _ _ _ rfl
        obtain ⟨rfl, rfl, rfl⟩ := pairing_fun hinv hpl hp'
        exact .inr ⟨l, σ.USR, o, σ.OSID, hn, hpl, hpa, ho'⟩
      · exact .inl (by have := corrupt_of_canFlow hus; rwa [hU.2] at this)
    · exact .inl (by have := corrupt_of_canFlow hkp.2; rwa [hU.2] at this)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [U6_UKCC_Update_Key_Change_Confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals try trivial
    exact fun _ => ⟨fun _ => hsrc, fun o up h => absurd h (pub_ne (by decide))⟩
  goalR U6_UKCC_Update_Key_Change_Confirmation
  have he := Trace.erase.mono _ _ hle
  have hout : keyOk (linkO σ.oid) σ.UK_i_USR_O (pub "Symmetric") σ.AK tr' := by
    refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hUI, ?_, fun _ => ?_, fun h => absurd h (pub_ne (by decide))⟩
    · rcases hUs with ⟨hp, -⟩ | ⟨l, o, -, hus, -, -⟩
      · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
      · exact .inr ⟨l, _, _, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hUI) hle hus⟩
    · rw [← hlk]; exact srcOkS_later hle hsrc
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hout, by rw [← hlk]; exact outKey_later hle hUI hokS⟩, ?_⟩
  all_goals try autoP
  refine hmac_pub' (by autoI) hout.1 ?_
  rcases hUs with ⟨hp, -⟩ | ⟨l, o, hU, hus, hpl, -⟩
  · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle hp)
  · rcases hus with hus | hus
    · have hu2 : σ.UK_i_USR_O.usage tr' = ukUsage σ.UK_i_USR_O l (pub "Symmetric") σ.AK :=
        (Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hUI)).symm.trans hus
      refine .inl ⟨fun K l' keys h x y z w hm => ?_, fun d l h => (uk_ne_sk (hu2.symm.trans h)).elim⟩
      obtain ⟨-, rfl, -, -⟩ := ukUsage_inj (hu2.symm.trans h)
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      exact ⟨σ.AK, σ.USR, o, pairing_later he hpl, .inr this.1.symm⟩
    · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle ⟨hUI, hus⟩)⟩

theorem u7s_ok : RuleInvF U7_receive_UKCC_from_Outstation (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf hinv hfr hpos _ hprems
  unfoldR U7_receive_UKCC_from_Outstation
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, hkcc⟩, ⟨po, -, -, hak, hpa, hlk, -, -⟩, -⟩ := hprems
  obtain ⟨hKI, a, u, o, hpl, hn, hus, hKl⟩ := hkcc.2.1 _ _ rfl
  rw [← hlk] at hpl hn hus
  obtain ⟨rfl, rfl, rfl⟩ := pairing_fun hinv hpa hpl
  have hsrc : srcOkS σ.linkid σ.UK_i_USR_O σ.AK tr := .inr ⟨σ.linkid, σ.USR, σ.OSID, σ.OSID, hn, hpa, hpa, .inl rfl⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro x hx
    simp only [U7_receive_UKCC_from_Outstation, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals try trivial
    exact fun _ => ⟨fun _ => hsrc, fun o up h => absurd h (pub_ne (by decide))⟩
  goalR U7_receive_UKCC_from_Outstation
  have hk : keyOk (linkU σ.uid) σ.UK_i_USR_O (pub "Symmetric") σ.AK tr' := by
    refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hKI,
      .inr ⟨_, _, _, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hKI) hle hus⟩,
      fun _ => ?_, fun h => absurd h (pub_ne (by decide))⟩
    rw [← hlk]; exact srcOkS_later hle hsrc
  have ho : ownKey (linkU σ.uid) σ.UK_i_USR_O (pub "Symmetric") σ.AK tr' := by
    rw [← hlk]
    exact ownKey_later hle hKI ⟨σ.AK, hus, ⟨fun h => absurd h (pub_ne (by decide)), fun _ => rfl⟩, hKl⟩
  exact ⟨⟨by autoP, by autoP, wfr_pub⟩, hk, ho⟩⟩

theorem u6a_ok : RuleInvF U6_UKCS_Update_Key_Change_Signature (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf hinv hfr hpos _ hprems
  unfoldR U6_UKCS_Update_Key_Change_Signature
  obtain ⟨⟨h1, h2, h3, -⟩, h4, ⟨up, -, hpu, hak, hpa, hlk, hup, hop, hbo⟩, h5, hIn⟩ := hprems
  obtain rfl : σ.user_priv_key = up := pk_inj hpu
  have hukc := tuple_args_publishable sig_known rfl hIn (by simp) _ List.mem_cons_self
  have hsg := tuple_args_publishable sig_known rfl hIn (by simp) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hae := tuple_args_publishable sig_known rfl hukc (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hUI := aenc_key_inv hae.1
  have hUu := uk_received_a hae hop
  have hh := tuple_args_publishable sig_known rfl hukc (by simp) _ List.mem_cons_self
  have hOPK : isFresh σ.outstation_priv_key = true := by simp only [hwf]
  have hokA : outKey σ.linkid σ.UK_i_USR_O (pub "Asymmetric") σ.outstation_priv_key tr := by
    have hae' := hae
    rw [eaenc, epk] at hae'
    rcases aenc_sig_inv hae' with hs | hpp
    · obtain ⟨up', hn, -, hus, hl⟩ := hs.2 σ.outstation_priv_key (epk _).symm σ.USR σ.UK_i_USR_O σ.CD_b rfl
      rw [hbo] at hus
      exact .inr ⟨σ.linkid, _, hus, ⟨fun _ => ⟨up', rfl⟩, fun h => (h rfl).elim⟩, hl,
        σ.AK, σ.USR, σ.OSID, σ.OSID, hpa, hpa, .inl rfl⟩
    · rcases pk_corrupt (L := fun _ => Label.secret) rfl hpp with h | h
      · exact h.elim
      · have opPub : σ.outstation_priv_key.Publishable tr := ⟨hop.1,fun t later _ => (Bytes.label _ tr).isCorrupt_mono _ _ later h⟩
        obtain ⟨plainI,enc⟩ := aenc_inv hae'
        have plain : ⟪σ.USR,σ.UK_i_USR_O,σ.CD_b⟫.Publishable tr := enc.elim
          (fun e => ⟨plainI,Label.canFlow_trans _ _ _ _ e.1 opPub.2⟩) id
        rw [hop.2.1] at h
        exact .inl ⟨tuple_args_publishable sig_known rfl plain (by simp) _ (by simp),.inr (.inr ⟨rfl,h⟩)⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [U6_UKCS_Update_Key_Change_Signature, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    intro heq
    refine ⟨fun h => absurd h (pub_ne (by decide)), fun o up' _ hk => ?_⟩
    obtain ⟨rfl, rfl⟩ := pair_inj hk
    have hv := heq _ _ List.mem_cons_self
    rcases app_verify sig_known rfl σ.ukcsu1 (⟪⟪σ.OSID, σ.CD_a, σ.CD_b, σ.KSQ⟫, aenc(⟪σ.USR, σ.UK_i_USR_O, σ.CD_b⟫, pk(σ.outstation_priv_key))⟫)
      (pk(σ.user_priv_key)) with ⟨k, hs1, hpk, -⟩ | hstuck
    · rw [epk] at hpk
      obtain rfl : σ.user_priv_key = k := by simpa using (node_inj hpk).2
      rw [hs1] at hsg
      rcases sign_inv hsg with hsp | hkp
      · rcases hup.2.2 with hu | hu
        · rw [hu] at hsp
          exact .inr (hsp.1 _ _ rfl _ _ _ _ _ rfl)
        · left; have := corrupt_of_canFlow hu; rwa [hup.2.1] at this
      · left; have := corrupt_of_canFlow hkp.2; rwa [hup.2.1] at this
    · exfalso
      have hv' : app sig "verify" [σ.ukcsu1, ⟪⟪σ.OSID, σ.CD_a, σ.CD_b, σ.KSQ⟫, aenc(⟪σ.USR, σ.UK_i_USR_O, σ.CD_b⟫, pk(σ.outstation_priv_key))⟫, pk(σ.user_priv_key)] =
          node "true" [] := hv.trans (app_reserved sig_known rfl (by decide) (by decide))
      rw [hstuck] at hv'
      exact absurd (node_inj hv').1 (by decide)
  goalR U6_UKCS_Update_Key_Change_Signature
  have hout : keyOk (linkO σ.oid) σ.UK_i_USR_O (pub "Asymmetric") σ.outstation_priv_key tr' := by
    refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hUI, ?_, fun h => absurd h (pub_ne (by decide)), fun _ => hOPK⟩
    rcases hUu with hp | ⟨l, keys, hu⟩
    · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
    · exact .inr ⟨l, _, _, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hUI) hle hu⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hout, by rw [← hlk]; exact outKey_later hle hUI hokA⟩, ?_⟩
  all_goals try autoP
  refine hmac_pub' (by autoI) hout.1 ?_
  rcases hUu with hp | ⟨l, keys, hu⟩
  · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle hp)
  · rcases hu with hu | hu
    · have hu2 : σ.UK_i_USR_O.usage tr' = ukUsage σ.UK_i_USR_O l (pub "Asymmetric") keys :=
        (Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hUI)).symm.trans hu
      refine .inl ⟨fun K l' keys' h => ?_, fun d l h => (uk_ne_sk (hu2.symm.trans h)).elim⟩
      obtain ⟨-, -, hm, -⟩ := ukUsage_inj (hu2.symm.trans h)
      exact absurd hm (pub_ne (by decide))
    · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle ⟨hUI, hu⟩)⟩

theorem u7a_ok : RuleInvF U7_receive_UKCC_from_Outstation_asymm (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf hinv hfr hpos _ hprems
  unfoldR U7_receive_UKCC_from_Outstation_asymm
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, hkcc⟩, ⟨po, -, -, hak, hpa, hlk, -, -⟩, -⟩ := hprems
  obtain ⟨hKI, hn, hus, hKl⟩ := hkcc.2.2 _ _ _ _ _ _ rfl
  rw [← hlk] at hn
  have hOPK : isFresh σ.outstation_priv_key = true := by simp only [hwf]
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro x hx
    simp only [U7_receive_UKCC_from_Outstation_asymm, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine fun _ => ⟨fun h => absurd h (pub_ne (by decide)), fun o up _ hk => ?_⟩
    obtain ⟨rfl, rfl⟩ := pair_inj hk
    exact .inr hn
  goalR U7_receive_UKCC_from_Outstation_asymm
  have hk : keyOk (linkU σ.uid) σ.UK_i_USR_O (pub "Asymmetric") σ.outstation_priv_key tr' :=
    ⟨Bytes.Invariant.mono_fast _ _ _ hle hKI,
      .inr ⟨_, _, _, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hKI) hle hus⟩,
      fun h => absurd h (pub_ne (by decide)), fun _ => hOPK⟩
  have ho : ownKey (linkU σ.uid) σ.UK_i_USR_O (pub "Asymmetric") σ.outstation_priv_key tr' :=
    ownKey_later hle hKI ⟨_, hus, ⟨fun _ => ⟨_, rfl⟩, fun h => (h rfl).elim⟩, hKl⟩
  exact ⟨⟨by autoP, by autoP, wfr_pub⟩, hk, ho⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨_, ukReveal_ok.toU⟩
    | exact ⟨_, cdskReveal_ok.toU⟩
    | exact ⟨_, mdskReveal_ok.toU⟩
    | exact ⟨_, akReveal_ok.toU⟩
    | exact ⟨_, apReveal_ok.toU⟩
    | exact ⟨_, upReveal_ok.toU⟩
    | exact ⟨_, opReveal_ok.toU⟩
    | exact ⟨_, authorityKey_ok⟩
    | exact ⟨_, countUp_ok.toU⟩
    | exact ⟨_, a2c_ok.toU⟩
    | exact ⟨_, a2m_ok.toU⟩
    | exact ⟨_, s3_ok.toU⟩
    | exact ⟨_, s4_ok.toU⟩
    | exact ⟨_, u2_ok.toU⟩
    | exact ⟨_, u3s_ok⟩
    | exact ⟨_, u3a_ok⟩
    | exact ⟨_, s5_ok.toU⟩
    | exact ⟨_, init_ok⟩
    | exact ⟨_, s1_ok.toU⟩
    | exact ⟨_, s2_ok.toU⟩
    | exact ⟨_, a3c_ok.toU⟩
    | exact ⟨_, a3cAgg_ok.toU⟩
    | exact ⟨_, a4c_ok.toU⟩
    | exact ⟨_, a4cIdle_ok.toU⟩
    | exact ⟨_, a4cWait_ok.toU⟩
    | exact ⟨_, aOutTimeout_ok.toU⟩
    | exact ⟨_, a3m_ok.toU⟩
    | exact ⟨_, a3mAgg_ok.toU⟩
    | exact ⟨_, a4m_ok.toU⟩
    | exact ⟨_, a4mIdle_ok.toU⟩
    | exact ⟨_, a4mWait_ok.toU⟩
    | exact ⟨_, aUserTimeout_ok.toU⟩
    | exact ⟨_, u6s_ok.toU⟩
    | exact ⟨_, u7s_ok.toU⟩
    | exact ⟨_, u6a_ok.toU⟩
    | exact ⟨_, u7a_ok.toU⟩

/-! ## The lemma -/

/-- **`update_key_secrecy`**, proven with Bob DyLean's methodology: a new update key has the label of
    its method, so a known one was revealed, or (for the symmetric method) its authority key was, or
    (for the asymmetric method) the outstation's private key was. -/
theorem update_key_secrecy_proof : update_key_secrecy := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  refine ⟨⟨fun id uk i ⟨hnor, hnew⟩ ⟨j, hK⟩ => ?_, fun id uk ak i ⟨⟨hnoak, hnor⟩, hnew⟩ ⟨j, hK⟩ => ?_⟩,
    fun id uk oprk uprk i ⟨⟨hnoop, hnor⟩, hnew⟩ ⟨j, hK⟩ => ?_⟩
  · obtain ⟨ri, hri, -, hI, hL, -⟩ := act_inv hinv hnew
    obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hI),
      hL (pub_ne (by decide))] at hKc
    rcases hKc with hr | ⟨hm, -⟩ | ⟨hm, -⟩
    · exact hnor hr
    · exact absurd hm (pub_ne (by decide))
    · exact absurd hm (pub_ne (by decide))
  · obtain ⟨ri, hri, -, hI, hL, -⟩ := act_inv hinv hnew
    obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hI),
      hL (pub_ne (by decide))] at hKc
    rcases hKc with hr | ⟨-, hr⟩ | ⟨hm, -⟩
    · exact hnor hr
    · exact hnoak hr
    · exact absurd hm (pub_ne (by decide))
  · obtain ⟨ri, hri, -, hI, -, hL, -⟩ := act_inv hinv hnew
    obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hI),
      hL oprk uprk rfl rfl] at hKc
    rcases hKc with hr | ⟨hm, -⟩ | ⟨-, hr⟩
    · exact hnor hr
    · exact absurd hm (pub_ne (by decide))
    · exact hnoop hr

/-- Two links of a pairing `(a, u, o)` and `(a, u, o')` with `o' = o ∨ o' = u` are one: the second
    case would make `u` its own outstation (`USR_and_OutstationID_distinct`), the first logs
    `Unique(<a, u, o>)` twice (`Unique_Pairings_id`). -/
theorem link_eq {tr : ExecTrace} (hres : Restrictions tr) {l l' a u o o' : Bytes}
    (h1 : pairing l' a u o tr) (h2 : pairing l a u o' tr) (ho : o' = o ∨ o' = u) : l = l' := by
  obtain ⟨j', hj', -, rfl⟩ := h1
  obtain ⟨j, hj, hd, rfl⟩ := h2
  rcases ho with rfl | rfl
  · rw [hres.2.2.1 _ j j' ⟨hj, hj'⟩]
  · exact ((hres.2.2.2.1 _ _ j hd).1 ⟨j, _, hd⟩).elim

/-- An action logged before the `k`-th step, `k ≤ i`, is logged before `i`. -/
theorem before_of_prefix {trP : ProofTrace} {k i : Nat} {a : LAction Action} (hk : k ≤ i)
    (h : ActionAt (trP.prefix k).erase r a) : ActionAt trP.erase r a ∧ r < i := by
  rw [Trace.erase_prefix] at h
  exact ⟨(actionAt_prefix h).2, by have := (actionAt_prefix h).1; omega⟩

/-- A symmetric-method update key whose authority key and itself are not revealed before `k ≤ i`
    is not corrupt at `k`. -/
theorem ukSym_not_corrupt {trP : ProofTrace} {i k : Nat} {uk ak : Bytes} (hk : k ≤ i)
    (hnoak : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.AuthorityKeyReveal ak)) ∧ r < i)
    (hnor : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.UpdateKeyReveal uk)) ∧ r < i) :
    ¬(ukLab uk (pub "Symmetric") ak).IsCorrupt (trP.prefix k).erase := by
  rintro (⟨r, hr⟩ | ⟨-, r, hr⟩ | ⟨hm, -⟩)
  · exact hnor ⟨r, before_of_prefix hk hr⟩
  · exact hnoak ⟨r, before_of_prefix hk hr⟩
  · exact absurd hm (pub_ne (by decide))

/-- The symmetric half of `update_key_sourced`. -/
theorem sourced_sym {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {id uk ak : Bytes} {i : Nat}
    (hnoak : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.AuthorityKeyReveal ak)) ∧ r < i)
    (hnor : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.UpdateKeyReveal uk)) ∧ r < i)
    (hs : ActionAt trP.erase i (LAction.user (Action.Sourced_UpdateKey id uk (pub "Symmetric") ak))) :
    ∃ j, ActionAt trP.erase j (LAction.user (Action.NewUpdateKey id uk (pub "Symmetric") ak)) ∧ j < i := by
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  rcases (hS fun a b hm => hres.1 a b i ⟨ri, hri, hm⟩).1 rfl with hc | ⟨l', u, o, o', ⟨j, hj⟩, h1, h2, ho⟩
  · exact (ukSym_not_corrupt (Nat.le_refl i) hnoak hnor hc).elim
  · have he := prefix_erase_le trP i
    obtain rfl := link_eq hres (pairing_later he h1) (pairing_later he h2) ho
    exact ⟨j, before_of_prefix (Nat.le_refl i) hj⟩

/-- The asymmetric half of `update_key_sourced`. -/
theorem sourced_asym {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {id uk oprk uprk : Bytes} {i : Nat}
    (hnor : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.UserPrivateKeyReveal uprk)) ∧ r < i)
    (hs : ActionAt trP.erase i
      (LAction.user (Action.Sourced_UpdateKey id uk (pub "Asymmetric") ⟪oprk, uprk⟫))) :
    ∃ j, ActionAt trP.erase j (LAction.user (Action.NewUpdateKey id uk (pub "Asymmetric") ⟪oprk, uprk⟫)) ∧
      j < i := by
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  rcases (hS fun a b hm => hres.1 a b i ⟨ri, hri, hm⟩).2 oprk uprk rfl rfl with ⟨r, hr⟩ | ⟨j, hj⟩
  · exact (hnor ⟨r, before_of_prefix (Nat.le_refl i) hr⟩).elim
  · exact ⟨j, before_of_prefix (Nat.le_refl i) hj⟩

/-- **`update_key_sourced`**, proven with Bob DyLean's methodology: a symmetric-method update key
    that an outstation accepts came from a link of the same pairing (its MAC names the pairing's
    outstation or user), unless it is corrupt, and the restrictions make the two links one; an
    asymmetric-method update key carries the user's signature, whose predicate names the link's
    `NewUpdateKey`, unless the user's private key was revealed. -/
theorem update_key_sourced_proof : update_key_sourced := by
  intro tr h _ hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  exact ⟨fun _ _ _ _ ⟨⟨hnoak, hnor⟩, hs⟩ => sourced_sym hinv hres hnoak hnor hs,
    fun _ _ _ _ _ ⟨hnor, hs⟩ => sourced_asym hinv hres hnor hs⟩

/-- Two events whose actions name the fresh value of the position before them are one event. -/
theorem same_pos {trP : ProofTrace} {i j : Nat} {a b : LAction Action} {v : Bytes}
    (ha : ActionAt trP.erase i a) (hb : ActionAt trP.erase j b)
    (h1 : v = freshAt ((trP.prefix i).length - 1) ∧ 0 < (trP.prefix i).length)
    (h2 : v = freshAt ((trP.prefix j).length - 1) ∧ 0 < (trP.prefix j).length) : i = j := by
  rw [prefix_len ha] at h1
  rw [prefix_len hb] at h2
  have := freshAt_inj (h1.1.symm.trans h2.1)
  omega

/-- **`update_key_agreement`**, proven with Bob DyLean's methodology: for the symmetric method, the
    source event of `update_key_sourced` and any other `NewUpdateKey` of the key agree, since a
    secret key's usage names its link, method and keys; for the asymmetric method, the key is the
    fresh value of its `NewUpdateKey` event (another method's keys are not a pair), so the two
    events are one. -/
theorem update_key_agreement_proof : update_key_agreement := by
  intro tr h _ hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  refine ⟨fun id id2 uk ak ak2 m i j ⟨⟨⟨⟨hnoak, hnor⟩, hs⟩, hn⟩, hji⟩ => ?_,
    fun id id2 uk oprk oprk2 uprk uprk2 m i j ⟨⟨⟨hnor, hs⟩, hn⟩, hji⟩ => ?_⟩
  · obtain ⟨j', hn', hj'⟩ := sourced_sym hinv hres hnoak hnor hs
    obtain ⟨-, -, -, hI', hL', -, hU', -⟩ := act_inv hinv hn'
    obtain ⟨-, -, -, hI, -, -, hU, -⟩ := act_inv hinv hn
    have hw' := Bytes.wellFormed_of_invariant _ _ hI'
    have hw := Bytes.wellFormed_of_invariant _ _ hI
    have hL := hL' (pub_ne (by decide))
    have hLj : uk.label (trP.prefix j) = ukLab uk (pub "Symmetric") ak := by
      rw [label_trP hw, ← label_trP hw', hL]
    have u1 : uk.usage trP = ukUsage uk id (pub "Symmetric") ak := by
      rcases hU' with hu | hu
      · rw [← Bytes.usage.mono _ _ _ (Trace.prefix_le trP j') hw', hu]
      · have := corrupt_of_canFlow hu
        rw [hL] at this
        exact (ukSym_not_corrupt (Nat.le_of_lt hj') hnoak hnor this).elim
    have u2 : uk.usage trP = ukUsage uk id2 m ak2 := by
      rcases hU with hu | hu
      · rw [← Bytes.usage.mono _ _ _ (Trace.prefix_le trP j) hw, hu]
      · have := corrupt_of_canFlow hu
        rw [hLj] at this
        exact (ukSym_not_corrupt (Nat.le_of_lt hji) hnoak hnor this).elim
    obtain ⟨-, rfl, rfl, rfl⟩ := ukUsage_inj (u1.symm.trans u2)
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨j', hn', -⟩ := sourced_asym hinv hres hnor hs
    obtain ⟨ri', hri', -, -, -, -, -, hc'⟩ := act_inv hinv hn'
    obtain ⟨ri, hri, hm, -, -, -, -, hc⟩ := act_inv hinv hn
    obtain ⟨-, hp', hl', hu'⟩ := hc'.resolve_left (fun h => absurd h.1 (pub_ne (by decide)))
      |>.resolve_left (fun h => absurd h.1 (pub_ne (by decide)))
    rcases hc with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hp, hl, -⟩
    · exact (pub_ne_pair hk.symm).elim
    · exact (fresh_ne_pair hk rfl).elim
    obtain rfl := same_pos hn' hn ⟨hp', hl'⟩ ⟨hp, hl⟩
    obtain rfl := eventLoggedAt_unique hri' hri
    obtain ⟨rfl, -, rfl, hk⟩ := hu' _ _ _ _ hm
    obtain ⟨rfl, rfl⟩ := pair_inj hk
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-! ## The session keys (D88) -/

/-- An update key whose method's keys and itself are not revealed before `k ≤ i` is not corrupt at `k`. -/
theorem uk_not_corrupt {trP : ProofTrace} {i k : Nat} {uk meth keys : Bytes} (hk : k ≤ i)
    (hnor : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.UpdateKeyReveal uk)) ∧ r < i)
    (hs : meth = pub "Symmetric" →
      ¬∃ r, ActionAt trP.erase r (LAction.user (Action.AuthorityKeyReveal keys)) ∧ r < i)
    (ha : meth = pub "Asymmetric" →
      ¬∃ r, ActionAt trP.erase r (LAction.user (Action.OutstationPrivateKeyReveal keys)) ∧ r < i) :
    ¬(ukLab uk meth keys).IsCorrupt (trP.prefix k).erase := by
  rintro (⟨r, hr⟩ | ⟨hm, r, hr⟩ | ⟨hm, r, hr⟩)
  · exact hnor ⟨r, before_of_prefix hk hr⟩
  · exact hs hm ⟨r, before_of_prefix hk hr⟩
  · exact ha hm ⟨r, before_of_prefix hk hr⟩

/-- The session keys an outstation accepts (`Sourced_SKs`) under an update key that is not corrupt:
    the user of its link made them (`NewSKs`, before), and they have the labels of session keys. -/
theorem sks_sourced {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {id uk c m meth keys : Bytes} {i : Nat}
    (hnc : ¬(ukLab uk meth keys).IsCorrupt (trP.prefix i).erase)
    (hs : ActionAt trP.erase i (LAction.user (Action.Sourced_SKs id uk c m meth keys))) :
    (∃ j, ActionAt trP.erase j (LAction.user (Action.NewSKs id uk c m meth keys)) ∧ j < i) ∧
      c.label trP = cdLab c uk meth keys ∧ m.label trP = mdLab m uk meth keys := by
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  rcases hS with hc | ⟨l', ⟨ak, u, o, o', h1, h2, ho⟩, ⟨j, hj⟩, hcw, hmw, hcl, hml⟩
  · exact (hnc hc).elim
  have he := prefix_erase_le trP i
  obtain rfl := link_eq hres (pairing_later he h1) (pairing_later he h2) ho
  exact ⟨⟨j, before_of_prefix (Nat.le_refl i) hj⟩, by rw [← label_trP hcw, hcl], by rw [← label_trP hmw, hml]⟩

/-- The session keys of a `Sourced_SKs` whose update key is never corrupt and which are never
    revealed are not known. -/
theorem sks_secret {trP : ProofTrace} (hinv : trP.Invariant) {id uk c m meth keys : Bytes} {i : Nat}
    (hnc : ¬(ukLab uk meth keys).IsCorrupt trP.erase)
    (hnc1 : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.CDSKReveal c)))
    (hnm1 : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.MDSKReveal m)))
    (hs : ActionAt trP.erase i (LAction.user (Action.Sourced_SKs id uk c m meth keys))) :
    ¬((∃ j, ActionAt trP.erase j (LAction.K c : LAction Action)) ∨
      (∃ j, ActionAt trP.erase j (LAction.K m : LAction Action))) := by
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  rcases hS with hc | ⟨-, -, -, hcw, hmw, hcl, hml⟩
  · exact (hnc ((ukLab uk meth keys).isCorrupt_mono _ _ (prefix_erase_le trP i) hc)).elim
  rintro (⟨j, hK⟩ | ⟨j, hK⟩)
  · obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP hcw, hcl] at hKc
    rcases hKc with h | h
    · exact hnc1 h
    · exact hnc h
  · obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP hmw, hml] at hKc
    rcases hKc with h | h
    · exact hnm1 h
    · exact hnc h

/-- **`session_key_secrecy`**, proven with Bob DyLean's methodology: session keys are corrupt only
    once revealed or once their update key is; the session keys an outstation accepts under an update
    key that is not corrupt are those its link's user made under that key (the update key's
    encryption predicate), and an asymmetric-method update key under `pk(o)` came from the user of
    `o`'s link, as `pk(o)` is as secret as `o` (D88), so its signature predicate holds. -/
theorem session_key_secrecy_proof : session_key_secrecy := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  refine ⟨⟨fun id uk c m i ⟨⟨⟨hnor, hnc⟩, hnm⟩, hs⟩ => sks_secret hinv ?_ hnc hnm hs,
    fun id uk ak c m i ⟨⟨⟨⟨hnoak, hnor⟩, hnc⟩, hnm⟩, hs⟩ => sks_secret hinv ?_ hnc hnm hs⟩,
    fun id uk c m oprk i ⟨⟨⟨⟨hnoop, hnor⟩, hnc⟩, hnm⟩, hs⟩ => sks_secret hinv ?_ hnc hnm hs⟩
  · rintro (hr | ⟨hm, -⟩ | ⟨hm, -⟩)
    · exact hnor hr
    · exact absurd hm (pub_ne (by decide))
    · exact absurd hm (pub_ne (by decide))
  · rintro (hr | ⟨-, hr⟩ | ⟨hm, -⟩)
    · exact hnor hr
    · exact hnoak hr
    · exact absurd hm (pub_ne (by decide))
  · rintro (hr | ⟨hm, -⟩ | ⟨-, hr⟩)
    · exact hnor hr
    · exact absurd hm (pub_ne (by decide))
    · exact hnoop hr

/-- **`sessionkeys_sourced`**, proven with Bob DyLean's methodology: `sks_sourced`, as the update
    key is not corrupt before the outstation accepts the session keys. -/
theorem sessionkeys_sourced_proof : sessionkeys_sourced := by
  intro tr h _ hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  refine ⟨⟨fun id uk c m i ⟨hnor, hs⟩ => (sks_sourced hinv hres ?_ hs).1,
    fun id uk ak c m i ⟨⟨hnoak, hnor⟩, hs⟩ => (sks_sourced hinv hres ?_ hs).1⟩,
    fun id uk c m oprk i ⟨⟨hnoop, hnor⟩, hs⟩ => (sks_sourced hinv hres ?_ hs).1⟩
  · exact uk_not_corrupt (Nat.le_refl i) hnor (fun h => absurd h (pub_ne (by decide)))
      (fun h => absurd h (pub_ne (by decide)))
  · exact uk_not_corrupt (Nat.le_refl i) hnor (fun _ => hnoak) (fun h => absurd h (pub_ne (by decide)))
  · exact uk_not_corrupt (Nat.le_refl i) hnor (fun h => absurd h (pub_ne (by decide))) (fun _ => hnoop)

/-- Two events whose actions name the fresh value of the position three before them are one event. -/
theorem same_pos3 {trP : ProofTrace} {i j : Nat} {a b : LAction Action} {v : Bytes}
    (ha : ActionAt trP.erase i a) (hb : ActionAt trP.erase j b)
    (h1 : v = freshAt ((trP.prefix i).length - 3) ∧ 3 ≤ (trP.prefix i).length)
    (h2 : v = freshAt ((trP.prefix j).length - 3) ∧ 3 ≤ (trP.prefix j).length) : i = j := by
  rw [prefix_len ha] at h1
  rw [prefix_len hb] at h2
  have := freshAt_inj (h1.1.symm.trans h2.1)
  omega

/-- **`skiup_agreement`**, proven with Bob DyLean's methodology: `sks_sourced` gives the `NewSKs` of
    the accepted session keys with the outstation's link, update key, method and keys; a `NewSKs`
    names the fresh value of the position three before it, so two of the same keys are one event,
    with one `NewSKs`. -/
theorem skiup_agreement_proof : skiup_agreement := by
  intro tr h _ hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  intro id id2 uk uk2 c m ty src ty2 src2 i j ⟨⟨⟨⟨⟨hnor, hna⟩, hns⟩, hs⟩, hn⟩, hji⟩
  have hnc : ¬(ukLab uk ty src).IsCorrupt (trP.prefix i).erase :=
    uk_not_corrupt (Nat.le_refl i) hnor (fun hm ⟨r, hr, _⟩ => hns.elim (fun h => h hm) (fun h => h ⟨r, hr⟩))
      (fun hm ⟨r, hr, _⟩ => hna.elim (fun h => h hm) (fun h => h ⟨r, hr⟩))
  obtain ⟨⟨j', hn', -⟩, -, -⟩ := sks_sourced hinv hres hnc hs
  obtain ⟨ri', hri', -, hp', hl', hu'⟩ := act_inv hinv hn'
  obtain ⟨ri, hri, hm, hp, hl, -⟩ := act_inv hinv hn
  obtain rfl := same_pos3 hn' hn ⟨hp', hl'⟩ ⟨hp, hl⟩
  obtain rfl := eventLoggedAt_unique hri' hri
  obtain ⟨rfl, rfl, -, -, rfl, rfl⟩ := hu' _ _ _ _ _ _ hm
  exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

end DNP3AsymmTraceExists
