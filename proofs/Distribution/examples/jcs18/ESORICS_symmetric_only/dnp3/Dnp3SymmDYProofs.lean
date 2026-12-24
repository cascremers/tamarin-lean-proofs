/-
  Design document §16 (D70): the lemmas `update_key_secrecy`, `sessionkey_secrecy_outst`,
  `update_key_sourced`, `sessionkeys_sourced`, `asdu_aliveness` and
  `asdu_agreement_implies_mode_agreement` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy`, proven
  with Bob DyLean's methodology, without hypotheses.

  An authority key `AK` is corrupt once `AuthorityKeyReveal(AK)` is logged; an update key `UK` once
  `UpdateKeyReveal(UK)` or any `AuthorityKeyReveal` is logged (`ukLabel`); a session key once its
  own reveal is logged or its update key is corrupt (`cdLabel`, `mdLabel`). Counters, challenges and
  identifiers are public. The MACs `hmac(m, k)` (declared a MAC with its key last) are public.

  An authority key's usage names it; an update key's usage names it, its link `l` and the link's
  pairing `(AK, USR, OSID)` (`ukUsage`, with `RuleInvU`). A link records its pairing through the
  actions `Unique(<AK, USR, OSID>)` and `Distinct(USR, OSID)` of its initial step, of which it is the
  fresh value of the position before (`pairing`, D62); a user's or outstation's link is the fresh
  value six (five) positions after its identifier. The encryption predicate of an authority key
  says that `<USR, uk, cd>` carries an update key of a link of a pairing `(AK, USR, o)`; that of an
  update key says that `<c, m, s>` carries session keys whose labels name it and that the key's link
  logged `NewSKs` for them. The MAC predicate of an update key says that a MAC `<x, y, z, w>` names
  the key's pairing's outstation or user. An outstation that accepts a new update key under its
  authority key, with a MAC naming its own identifier `OSID`, thus has the update key of a link of
  `(AK, USR, o)` with `OSID = o` or `OSID = USR`; the restrictions `USR_and_OutstationID_distinct` and
  `Unique_Pairings_id` make that link its own. This gives the two `_sourced` lemmas.

  A session key's usage names its direction and the link it was made for. The MAC predicate of a
  session key says that a MAC of a normal reply `<c, ac, asdu>` or an aggressive one
  `<'amode', c, ch, asdu>` (`asdu` public, so the shapes are disjoint) comes with a sent reply
  `<c, u', MAC>` of that mode and direction, by a link that matches the key's link and whose pairing's
  user is `u'`. A receiver whose session keys, update key and authority keys are not revealed thus
  has a matching `SentASDU`; the restrictions make the links one, and a link's initial step logs one
  `Distinct`, so its pairing's user is the receiver's (`pairing_fun`). For mode agreement, a sent
  reply with the same `AR` has the same MAC and session key, whose usage gives the direction and the
  link, and the message's shape gives the mode.

  (This proof uses its own copy of the theory. `Distribution/examples/jcs18/ESORICS_symmetric_only/dnp3/Dnp3SymmProofs.lean` proves
  `countervalue_uniqueness` of the same theory.)
-/
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.DyLeanTheory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace DNP3

#tamarin_proof_traces roles [("hmac", Tamarin.Role.macR)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- Some authority key was revealed. -/
def anyAK (tr : ExecTrace) : Prop := ∃ k j, ActionAt tr j (LAction.user (Action.AuthorityKeyReveal k))

theorem anyAK_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : anyAK tr1) : anyAK tr2 :=
  let ⟨k, j, hj⟩ := h; ⟨k, j, actionAt_later hle hj⟩

/-- An authority key: corrupt once `AuthorityKeyReveal(AK)` is logged. -/
def akLabel (AK : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.AuthorityKeyReveal AK))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- An update key: corrupt once revealed, or once some authority key is revealed. -/
def ukLabel (UK : Bytes) : Label where
  IsCorrupt tr := (∃ j, ActionAt tr j (LAction.user (Action.UpdateKeyReveal UK))) ∨ anyAK tr
  isCorrupt_mono _ _ hle := fun h => h.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩) (anyAK_later hle)

/-- A control-direction session key under the update key `UK`. -/
def cdLabel (C UK : Bytes) : Label where
  IsCorrupt tr := (∃ j, ActionAt tr j (LAction.user (Action.CDSKReveal C))) ∨ (ukLabel UK).IsCorrupt tr
  isCorrupt_mono _ _ hle := fun h => h.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩)
    ((ukLabel UK).isCorrupt_mono _ _ hle)

/-- A monitoring-direction session key under the update key `UK`. -/
def mdLabel (M UK : Bytes) : Label where
  IsCorrupt tr := (∃ j, ActionAt tr j (LAction.user (Action.MDSKReveal M))) ∨ (ukLabel UK).IsCorrupt tr
  isCorrupt_mono _ _ hle := fun h => h.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩)
    ((ukLabel UK).isCorrupt_mono _ _ hle)

/-- The action `a` is logged. -/
def logged (tr : ExecTrace) (a : Action) : Prop := ∃ j, ActionAt tr j (LAction.user a)

theorem logged_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {a : Action} (h : logged tr1 a) : logged tr2 a :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- An authority key's usage names it. -/
def akUsage (AK : Bytes) : Usage := { type := "DNP3AuthorityKey", tag := "", data := some AK }
/-- The usage of the update key `UK` of the link `l` of the pairing `(a, u, o)` (authority key, user,
    outstation). -/
def ukUsage (UK l a u o : Bytes) : Usage := { type := "DNP3UpdateKey", tag := "", data := some ⟪UK, l, a, u, o⟫ }

theorem ak_ne_uk {A K l a u o : Bytes} (h : akUsage A = ukUsage K l a u o) : False := by
  simp [akUsage, ukUsage] at h
/-- The usage of a session key of the direction `d` (`'control'` or `'monitor'`) made for the link `l`. -/
def skUsage (d l : Bytes) : Usage := { type := "DNP3SessionKey", tag := "", data := some ⟪d, l⟫ }
theorem uk_ne_sk {K l a u o d l' : Bytes} (h : ukUsage K l a u o = skUsage d l') : False := by
  simp [ukUsage, skUsage] at h
theorem ak_ne_sk {A d l : Bytes} (h : akUsage A = skUsage d l) : False := by
  simp [akUsage, skUsage] at h
theorem akUsage_inj {A A' : Bytes} (h : akUsage A = akUsage A') : A = A' := by
  simp only [akUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The fresh value `n` positions after the fresh value `v` (D62). -/
def shiftFresh (v : Bytes) (n : Nat) : Bytes :=
  match v.view? Random.BytesPart.Functor with
  | some r => freshAt (r.timestamp + n)
  | none => v

theorem shiftFresh_freshAt (t n : Nat) : shiftFresh (freshAt t) n = freshAt (t + n) := by
  simp [shiftFresh, freshAt, BytesView.view?_pack]

/-- The link `l` of the pairing `(a, u, o)`: its initial step logged `Unique(<a, u, o>)` and
    `Distinct(u, o)`, and `l` is the fresh value of the position before that step (D62). -/
def pairing (l a u o : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Unique ⟪a, u, o⟫)) ∧
    ActionAt tr j (LAction.user (Action.Distinct u o)) ∧ l = freshAt (j - 1)

theorem pairing_later {l a u o : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : pairing l a u o tr1) :
    pairing l a u o tr2 :=
  let ⟨j, h1, h2, h3⟩ := h; ⟨j, actionAt_later hle h1, actionAt_later hle h2, h3⟩

/-- The links `l` and `l'` have pairings `(a, u, o)` and `(a, u, o')` with `o' = o ∨ o' = u`; the
    restrictions make them one (`link_eq`). -/
def linkMatch (l l' : Bytes) (tr : ExecTrace) : Prop :=
  ∃ a u o o', pairing l a u o tr ∧ pairing l' a u o' tr ∧ (o' = o ∨ o' = u)

theorem linkMatch_later {l l' : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : linkMatch l l' tr1) :
    linkMatch l l' tr2 :=
  let ⟨a, u, o, o', h1, h2, h3⟩ := h; ⟨a, u, o, o', pairing_later hle h1, pairing_later hle h2, h3⟩

/-- A reply `<c, u', hmac(m, k)>` of the mode `mode` and the direction `d` was sent for a link that
    matches `l`, by the user `u'` of that link's pairing. -/
def sentMac (d l c mode m k : Bytes) (tr : ExecTrace) : Prop :=
  ∃ l' u' a' o'', logged tr (Action.SentASDU l' ⟪c, u', hmac(m, k)⟫ mode d) ∧ linkMatch l l' tr ∧ pairing l' a' u' o'' tr

theorem sentMac_later {d l c mode m k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : sentMac d l c mode m k tr1) :
    sentMac d l c mode m k tr2 :=
  let ⟨l', u', a', o'', h1, h2, h3⟩ := h
  ⟨l', u', a', o'', logged_later hle h1, linkMatch_later hle h2, pairing_later hle h3⟩

/-- What a MAC under a session key of the direction `d` for the link `l` says: a normal reply
    `<c, ac, asdu>` or an aggressive one `<'amode', c, ch, asdu>` (with a public `asdu`) was sent. -/
def asduMac (d l m k : Bytes) (tr : ExecTrace) : Prop :=
  (∀ c ac asdu, m = ⟪c, ac, asdu⟫ → isPub asdu = true → sentMac d l c (pub "normal") m k tr) ∧
  (∀ c ch asdu, m = ⟪pub "amode", c, ch, asdu⟫ → isPub asdu = true → sentMac d l c (pub "aggressive") m k tr)

theorem asduMac_later {d l m k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : asduMac d l m k tr1) :
    asduMac d l m k tr2 :=
  ⟨fun c ac asdu hm hp => sentMac_later hle (h.1 c ac asdu hm hp),
   fun c ch asdu hm hp => sentMac_later hle (h.2 c ch asdu hm hp)⟩

/-- An update key `UK` of the link `l` of the pairing `(a, u, o)`, for the predicates. -/
def ukKey [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (UK l a u o : Bytes) (tr : ProofTrace) : Prop :=
  UK.WellFormed tr ∧ UK.label tr = ukLabel UK ∧ UK.HasUsage (ukUsage UK l a u o) tr ∧
    pairing l a u o tr.erase ∧ logged tr.erase (Action.NewUpdateKey l UK)

instance preds : AppPreds where
  encPred u m tr :=
    (∀ A, u = akUsage A → ∀ usr uk cd, m = ⟪usr, uk, cd⟫ → isPub usr = true ∧ ∃ l o, ukKey uk l A usr o tr) ∧
    (∀ K l a us o, u = ukUsage K l a us o → ∀ c k s, m = ⟪c, k, s⟫ →
      c.WellFormed tr ∧ c.label tr = cdLabel c K ∧ k.WellFormed tr ∧ k.label tr = mdLabel k K ∧
        c.HasUsage (skUsage (pub "control") l) tr ∧ k.HasUsage (skUsage (pub "monitor") l) tr ∧
        ∃ k', logged tr.erase (Action.NewSKs l K c k'))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := (∀ K l a u o, k.usage tr = ukUsage K l a u o → ∀ x y z w, m = ⟪x, y, z, w⟫ → x = o ∨ x = u) ∧
    (∀ d l, k.usage tr = skUsage d l → asduMac d l m k tr.erase)

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 hwf hle h
    refine ⟨fun A hu usr uk cd hm => ?_, fun K l a us o hu c k s hm => ?_⟩
    · obtain ⟨hpu, l, o, hw, hl, hus, hp, hn⟩ := h.1 A hu usr uk cd hm
      exact ⟨hpu, l, o, Bytes.WellFormed.mono uk tr1 tr2 hle hw, by rw [← Bytes.label.mono uk tr1 tr2 hle hw]; exact hl,
        Bytes.HasUsage.mono uk _ tr1 tr2 hw hle hus, pairing_later (Trace.erase.mono _ _ hle) hp,
        logged_later (Trace.erase.mono _ _ hle) hn⟩
    · obtain ⟨hwc, hc, hwk, hk, huc, huk, k', hn⟩ := h.2 K l a us o hu c k s hm
      exact ⟨Bytes.WellFormed.mono c tr1 tr2 hle hwc, by rw [← Bytes.label.mono c tr1 tr2 hle hwc]; exact hc,
        Bytes.WellFormed.mono k tr1 tr2 hle hwk, by rw [← Bytes.label.mono k tr1 tr2 hle hwk]; exact hk,
        Bytes.HasUsage.mono c _ tr1 tr2 hwc hle huc, Bytes.HasUsage.mono k _ tr1 tr2 hwk hle huk,
        k', logged_later (Trace.erase.mono _ _ hle) hn⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 hwk _ hle h
    refine ⟨fun K l a u o hu => ?_, fun d l hu => ?_⟩
    · rw [← Bytes.usage.mono k tr1 tr2 hle hwk] at hu
      exact h.1 K l a u o hu
    · rw [← Bytes.usage.mono k tr1 tr2 hle hwk] at hu
      exact asduMac_later (Trace.erase.mono _ _ hle) (h.2 d l hu)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An authority key. -/
def akI (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = akLabel k ∧ k.HasUsage (akUsage k) tr

/-- An update key of the link `l` of the pairing `(a, u, o)`. -/
def ukI (k l a u o : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = ukLabel k ∧ k.HasUsage (ukUsage k l a u o) tr ∧ pairing l a u o tr.erase ∧
    logged tr.erase (Action.NewUpdateKey l k)

theorem akI_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : akI k tr1) : akI k tr2 := lift3 hle h
theorem ukI_later {k l a u o : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ukI k l a u o tr1) :
    ukI k l a u o tr2 :=
  ⟨(lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩).1, (lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩).2.1, (lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩).2.2,
    pairing_later (Trace.erase.mono _ _ hle) h.2.2.2.1, logged_later (Trace.erase.mono _ _ hle) h.2.2.2.2⟩

theorem ukI_key {k l a u o : Bytes} {tr : ProofTrace} (h : ukI k l a u o tr) : ukKey k l a u o tr :=
  ⟨Bytes.wellFormed_of_invariant _ _ h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The link of a user `uid` and of an outstation `oid`: the fresh value six (five) positions later in
    their initial step (D62). -/
abbrev linkU (uid : Bytes) : Bytes := shiftFresh uid 6
abbrev linkO (oid : Bytes) : Bytes := shiftFresh oid 5

/-- Session keys `c`, `m` under the update key `uk`, for the link `L`: publishable with `uk` corrupt,
    or with labels under `uk` and usages of a link that matches `L`. -/
def sessOk (uk c m L : Bytes) (tr : ProofTrace) : Prop :=
  (c.Publishable tr ∧ m.Publishable tr ∧ (ukLabel uk).IsCorrupt tr.erase) ∨
    (c.label tr = cdLabel c uk ∧ m.label tr = mdLabel m uk ∧ ∃ l, linkMatch l L tr.erase ∧
      c.HasUsage (skUsage (pub "control") l) tr ∧ m.HasUsage (skUsage (pub "monitor") l) tr)

theorem sessOk_later {uk c m L : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hc : c.Invariant tr1)
    (hm : m.Invariant tr1) (h : sessOk uk c m L tr1) : sessOk uk c m L tr2 := by
  have he := Trace.erase.mono _ _ hle
  have wc := Bytes.wellFormed_of_invariant _ _ hc
  have wm := Bytes.wellFormed_of_invariant _ _ hm
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, l, h3, h4, h5⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle h1, Bytes.Publishable.mono_fast _ _ _ hle h2,
      (ukLabel uk).isCorrupt_mono _ _ he h3⟩
  · exact .inr ⟨by rw [← Bytes.label.mono _ _ _ hle wc]; exact h1, by rw [← Bytes.label.mono _ _ _ hle wm]; exact h2,
      l, linkMatch_later he h3, Bytes.HasUsage.mono _ _ _ _ wc hle h4, Bytes.HasUsage.mono _ _ _ _ wm hle h5⟩

/-- A party's session keys: in the state `'OK'`, made under an update key that its step logged. -/
def sessKeysOk (L st c m : Bytes) (tr : ProofTrace) : Prop :=
  st.Publishable tr ∧ c.Invariant tr ∧ m.Invariant tr ∧
    (st = pub "OK" → ∃ uk, logged tr.erase (Action.UpdateKeyUsedForSKs L uk c m) ∧ sessOk uk c m L tr)

theorem sessKeysOk_later {L st c m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : sessKeysOk L st c m tr1) :
    sessKeysOk L st c m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
    Bytes.Invariant.mono_fast _ _ _ hle h.2.2.1, fun hs => let ⟨uk, h1, h2⟩ := h.2.2.2 hs
      ⟨uk, logged_later (Trace.erase.mono _ _ hle) h1, sessOk_later hle h.2.1 h.2.2.1 h2⟩⟩

/-- Where an update key came from: it is corrupt, or it is the update key of a link `l'` whose
    pairing `(a, u, o)` matches the pairing `(a, u, o')` of the link `l` up to `o' = o ∨ o' = u`. -/
def srcOk (l uk : Bytes) (tr : ProofTrace) : Prop :=
  (ukLabel uk).IsCorrupt tr.erase ∨ ∃ l' a u o o', logged tr.erase (Action.NewUpdateKey l' uk) ∧
    pairing l' a u o tr.erase ∧ pairing l a u o' tr.erase ∧ (o' = o ∨ o' = u)

/-- An outstation's update key. -/
def outK (oid k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ (k.Publishable tr ∨ ∃ l a u o, k.HasUsage (ukUsage k l a u o) tr) ∧
    ((ukLabel k).IsCorrupt tr.erase ∨ ∃ l a u o o', ukI k l a u o tr ∧ pairing (linkO oid) a u o' tr.erase ∧
      (o' = o ∨ o' = u))

theorem outK_later {oid k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : outK oid k tr1) : outK oid k tr2 := by
  obtain ⟨hi, hu, hs⟩ := h
  have hwf := Bytes.wellFormed_of_invariant _ _ hi
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hi, ?_, ?_⟩
  · rcases hu with hp | ⟨l, a, u, o, hu⟩
    · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
    · exact .inr ⟨l, a, u, o, Bytes.HasUsage.mono k _ tr1 tr2 hwf hle hu⟩
  · rcases hs with hc | ⟨l, a, u, o, o', h1, h2, h3⟩
    · exact .inl ((ukLabel k).isCorrupt_mono _ _ (Trace.erase.mono _ _ hle) hc)
    · exact .inr ⟨l, a, u, o, o', ukI_later hle h1, pairing_later (Trace.erase.mono _ _ hle) h2, h3⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_UpdateKey l k => ∃ a u o, ukI k l a u o tr
    | .CDSKToReveal k => ∃ K, k.Invariant tr ∧ k.label tr = cdLabel k K
    | .MDSKToReveal k => ∃ K, k.Invariant tr ∧ k.label tr = mdLabel k K
    | .F_AuthorityKey k => akI k tr
    | .L_Counter _ v => v.Publishable tr
    | .L_CounterValue _ v => v.Publishable tr
    | .L_OutstationState _ ksq _ _ c m st => ksq.Publishable tr ∧ c.Publishable tr ∧ m.Publishable tr ∧
        st.Publishable tr
    | .F_OutstationInvariants oid ak u o l => akI ak tr ∧ pairing l ak u o tr.erase ∧ l = linkO oid
    | .F_OutWaitForReply _ ksq _ _ c m ch => ksq.Publishable tr ∧ c.Publishable tr ∧ m.Publishable tr ∧
        ch.Publishable tr
    | .F_OutCCSInvariant _ _ ac => ac.Publishable tr
    | .L_UserState _ _ _ c m st => c.Publishable tr ∧ m.Publishable tr ∧
        ∀ x, st = ⟪pub "WaitForReply", x⟫ → x.Publishable tr
    | .F_UserInvariants uid ak u o l => akI ak tr ∧ pairing l ak u o tr.erase ∧ l = linkU uid
    | .F_UserWaitForReply _ _ _ c m ch => c.Publishable tr ∧ m.Publishable tr ∧ ch.Publishable tr
    | .F_UserMCSInvariant _ _ ac => ac.Publishable tr
    | .UserUpdateKey uid _ k => ∃ a u o, ukI k (linkU uid) a u o tr
    | .F_UserSessKeys uid _ st c m => sessKeysOk (linkU uid) st c m tr
    | .L_OutSentKeyStatus _ x => x.Publishable tr
    | .OutUpdateKey oid _ k => outK oid k tr
    | .F_OutSessKeys oid _ st c m => sessKeysOk (linkO oid) st c m tr
    | .OutUpdateKeyChallenge _ cd => cd.Publishable tr
    | .F_WaitForKCC uid _ _ c m k => c.Publishable tr ∧ m.Publishable tr ∧
        ∀ x K, k = hmac(x, K) → ∃ a u o, ukI K (linkU uid) a u o tr
    | .UserCCSInvariant _ _ ci ac => ci.Publishable tr ∧ ac.Publishable tr
    | .OutMCSInvariant _ _ ci ac => ci.Publishable tr ∧ ac.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have P := fun (x : Bytes) (hx : x.Publishable tr1) => Bytes.Publishable.mono_fast x tr1 tr2 hle hx
    have I := fun (x : Bytes) (hx : x.Invariant tr1) => Bytes.Invariant.mono_fast x tr1 tr2 hle hx
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | F_UpdateKey _ k => obtain ⟨a, u, o, h⟩ := h; exact ⟨a, u, o, ukI_later hle h⟩
    | CDSKToReveal k =>
      obtain ⟨K, hi, hl⟩ := h
      exact ⟨K, I _ hi, by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl⟩
    | MDSKToReveal k =>
      obtain ⟨K, hi, hl⟩ := h
      exact ⟨K, I _ hi, by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl⟩
    | F_AuthorityKey k => exact akI_later hle h
    | L_Counter _ v => exact P _ h
    | L_CounterValue _ v => exact P _ h
    | L_OutstationState _ ksq _ _ c m st => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2.1, P _ h.2.2.2⟩
    | F_OutstationInvariants _ ak _ _ _ => exact ⟨akI_later hle h.1, pairing_later he h.2.1, h.2.2⟩
    | F_OutWaitForReply _ ksq _ _ c m ch => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2.1, P _ h.2.2.2⟩
    | F_OutCCSInvariant _ _ ac => exact P _ h
    | L_UserState _ _ _ c m st => exact ⟨P _ h.1, P _ h.2.1, fun x hx => P _ (h.2.2 x hx)⟩
    | F_UserInvariants _ ak _ _ _ => exact ⟨akI_later hle h.1, pairing_later he h.2.1, h.2.2⟩
    | F_UserWaitForReply _ _ _ c m ch => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2⟩
    | F_UserMCSInvariant _ _ ac => exact P _ h
    | UserUpdateKey _ _ k => obtain ⟨a, u, o, h⟩ := h; exact ⟨a, u, o, ukI_later hle h⟩
    | F_UserSessKeys _ _ st c m => exact sessKeysOk_later hle h
    | L_OutSentKeyStatus _ x => exact P _ h
    | OutUpdateKey _ _ k => exact outK_later hle h
    | F_OutSessKeys _ _ st c m => exact sessKeysOk_later hle h
    | OutUpdateKeyChallenge _ cd => exact P _ h
    | F_WaitForKCC _ _ _ c m k =>
      exact ⟨P _ h.1, P _ h.2.1, fun x K hk => let ⟨a, u, o, h'⟩ := h.2.2 x K hk; ⟨a, u, o, ukI_later hle h'⟩⟩
    | UserCCSInvariant _ _ ci ac => exact ⟨P _ h.1, P _ h.2⟩
    | OutMCSInvariant _ _ ci ac => exact ⟨P _ h.1, P _ h.2⟩

/-- A session key of the direction `dir` is corrupt: its update key is, or its own reveal. -/
def keyBad (dir uk cdsk mdsk : Bytes) (trL : ExecTrace) : Prop :=
  (ukLabel uk).IsCorrupt trL ∨ (dir = pub "control" ∧ logged trL (Action.CDSKReveal cdsk)) ∨
    (dir = pub "monitor" ∧ logged trL (Action.MDSKReveal mdsk))

/-- A session key's label by its direction. -/
def keyLab (dir k uk : Bytes) (tr : ProofTrace) : Prop :=
  (dir = pub "control" → k.label tr = cdLabel k uk) ∧ (dir = pub "monitor" → k.label tr = mdLabel k uk)

/-- The shape of a reply's MAC message: normal `<c, ac, asdu>` or aggressive `<'amode', c, ch, asdu>`. -/
def shapeOk (mode c m : Bytes) : Prop :=
  (mode = pub "normal" ∧ ∃ ac asdu, m = ⟪c, ac, asdu⟫ ∧ isPub asdu = true) ∨
    (mode = pub "aggressive" ∧ ∃ ch asdu, m = ⟪pub "amode", c, ch, asdu⟫ ∧ isPub asdu = true)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Distinct u o => 0 < tr.length ∧ ∀ x y, LAction.user (Action.Distinct x y) ∈ acts → x = u ∧ y = o
    | .SentASDU l ar mode dir => ∃ c u m k, ar = ⟪c, u, hmac(m, k)⟫ ∧ k.Invariant tr ∧ shapeOk mode c m ∧
        (k.Publishable tr ∨ ∃ l0, k.usage tr = skUsage dir l0 ∧ linkMatch l0 l tr.erase)
    | .AuthASDU l ar mode dir => ∃ cdsk mdsk, LAction.user (Action.UsingSessKeys cdsk mdsk) ∈ acts ∧
        ∃ uk k, logged tr.erase (Action.UpdateKeyUsedForSKs l uk cdsk mdsk) ∧ k.Invariant tr ∧
          ((dir = pub "control" ∧ k = cdsk) ∨ (dir = pub "monitor" ∧ k = mdsk)) ∧
          (keyBad dir uk cdsk mdsk tr.erase ∨ (keyLab dir k uk tr ∧ ∃ c u m l0 a o, ar = ⟪c, u, hmac(m, k)⟫ ∧
            pairing l a u o tr.erase ∧ k.usage tr = skUsage dir l0 ∧ linkMatch l0 l tr.erase ∧
            sentMac dir l0 c mode m k tr.erase))
    | .NewUpdateKey _ uk => uk.Invariant tr ∧ uk.label tr = ukLabel uk
    | .Sourced_UpdateKey l uk => srcOk l uk tr
    | .Sourced_SKs l uk c m =>
        ((c.Invariant tr ∧ c.label tr = cdLabel c uk ∧ m.Invariant tr ∧ m.label tr = mdLabel m uk) ∨
          (ukLabel uk).IsCorrupt tr.erase) ∧
        ((ukLabel uk).IsCorrupt tr.erase ∨ ∃ l' a u o o' m', logged tr.erase (Action.NewSKs l' uk c m') ∧
          pairing l' a u o tr.erase ∧ pairing l a u o' tr.erase ∧ (o' = o ∨ o' = u))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem skUsage_inj {d l d' l' : Bytes} (h : skUsage d l = skUsage d' l') : d = d' ∧ l = l' := by
  simp only [skUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem ukUsage_inj {K l a u o K' l' a' u' o' : Bytes} (h : ukUsage K l a u o = ukUsage K' l' a' u' o') :
    K = K' ∧ l = l' ∧ a = a' ∧ u = u' ∧ o = o' := by
  simp only [ukUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this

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
    | (with_reducible apply h_pub) <;> autoP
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

/-! ## The rules keep the invariant -/

theorem ukReveal_ok : RuleInvF Update_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR Update_key_reveal
  refine ⟨by simp [eventInv_mkInstance, Update_key_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR Update_key_reveal
  obtain ⟨a, u, o, hk⟩ := hprems
  have hk := ukI_later hle hk
  have hj := actionAt_of_loggedAt hlog (a := Action.UpdateKeyReveal σ.k) (by simp [Update_key_reveal])
  refine ⟨hk.1, ?_⟩
  rw [hk.2.1]
  intro trL hL _
  exact .inl ⟨_, actionAt_later hL hj⟩⟩

theorem cdskReveal_ok : RuleInvF cdsk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR cdsk_reveal
  refine ⟨by simp [eventInv_mkInstance, cdsk_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR cdsk_reveal
  obtain ⟨K, hi, hl⟩ := hprems
  have hj := actionAt_of_loggedAt hlog (a := Action.CDSKReveal σ.k1) (by simp [cdsk_reveal])
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hi, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hi), hl]
  intro trL hL _
  exact .inl ⟨_, actionAt_later hL hj⟩⟩

theorem mdskReveal_ok : RuleInvF mdsk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR mdsk_reveal
  refine ⟨by simp [eventInv_mkInstance, mdsk_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR mdsk_reveal
  obtain ⟨K, hi, hl⟩ := hprems
  have hj := actionAt_of_loggedAt hlog (a := Action.MDSKReveal σ.k1) (by simp [mdsk_reveal])
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hi, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hi), hl]
  intro trL hL _
  exact .inl ⟨_, actionAt_later hL hj⟩⟩

theorem akReveal_ok : RuleInvF authority_key_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR authority_key_reveal
  refine ⟨by simp [eventInv_mkInstance, authority_key_reveal, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR authority_key_reveal
  have hk := akI_later hle hprems
  have hj := actionAt_of_loggedAt hlog (a := Action.AuthorityKeyReveal σ.k1) (by simp [authority_key_reveal])
  refine ⟨hk.1, ?_⟩
  rw [hk.2.1]
  intro trL hL _
  exact ⟨_, actionAt_later hL hj⟩⟩

theorem authorityKey_ok : RuleInvU Authority_Key (fun _ _ => (fun v => akLabel v, fun v => akUsage v)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  refine ⟨by simp [eventInv_mkInstance, Authority_Key, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR Authority_Key
  exact lift3 hle (hfr 0 (by decide))⟩

theorem countUp_ok : RuleInvF CountUp (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR CountUp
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
  all_goals first | autoP | (apply wfr_ok; autoP)⟩

theorem u2_ok : RuleInvF U2_UKCRp_Key_Change_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U2_UKCRp_Key_Change_Reply
  obtain - := hprems
  refine ⟨by simp [eventInv_mkInstance, U2_UKCRp_Key_Change_Reply, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR U2_UKCRp_Key_Change_Reply
  refine ⟨?_, ?_⟩ <;> autoP⟩

theorem s5_ok : RuleInvF S5_receive_SKS_confirmation (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S5_receive_SKS_confirmation
  obtain ⟨⟨h1, h2, -⟩, h3, -, h4⟩ := hprems
  have hc := tuple_args_publishable sig_known rfl h1 (by simp) σ.cCSQ (by simp)
  have hm := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  refine ⟨by simp [eventInv_mkInstance, S5_receive_SKS_confirmation, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR S5_receive_SKS_confirmation
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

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

/-! ### Replies -/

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
theorem sess_key {tr : ProofTrace} {dir uk c m k L : Bytes}
    (hdir : (dir = pub "control" ∧ k = c) ∨ (dir = pub "monitor" ∧ k = m))
    (hcI : c.Invariant tr) (hmI : m.Invariant tr) (hso : sessOk uk c m L tr) :
    k.Publishable tr ∨ ∃ l0, k.usage tr = skUsage dir l0 ∧ linkMatch l0 L tr.erase := by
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
    (hkey : k.Publishable tr ∨ ∃ l0, k.usage tr = skUsage dir l0 ∧ linkMatch l0 l tr.erase)
    (hpa : pairing l a u o tr.erase)
    (hlog : logged tr'.erase (Action.SentASDU l ⟪cc, u, hmac(mm, k)⟫ mode dir))
    (hsh : ∀ l0, sentMac dir l0 cc mode mm k tr'.erase → asduMac dir l0 mm k tr'.erase) :
    hmac(mm, k).Publishable tr' := by
  have he := Trace.erase.mono _ _ hle
  refine hmac_pub' hmm (Bytes.Invariant.mono_fast _ _ _ hle hkI) ?_
  rcases hkey with hp | ⟨l0, hu, hlm⟩
  · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle hp)
  · have hu' : k.usage tr' = skUsage dir l0 :=
      (Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hkI)).symm.trans hu
    refine .inl ⟨fun K l' a' u' o' h => (uk_ne_sk (h.symm.trans hu')).elim, fun d l' h => ?_⟩
    obtain ⟨rfl, rfl⟩ := skUsage_inj (hu'.symm.trans h)
    exact hsh l0 ⟨l, u, a, o, hlog, linkMatch_later he hlm, pairing_later he hpa⟩

/-- A received reply: its key is corrupt, or its MAC names a sent reply. -/
theorem recv_key {tr : ProofTrace} {dir uk c m k L cc u mm mode a o : Bytes}
    (hdir : (dir = pub "control" ∧ k = c) ∨ (dir = pub "monitor" ∧ k = m))
    (hcI : c.Invariant tr) (hmI : m.Invariant tr) (hso : sessOk uk c m L tr)
    (hpa : pairing L a u o tr.erase) (hmp : hmac(mm, k).Publishable tr)
    (hsh : ∀ l0, asduMac dir l0 mm k tr.erase → sentMac dir l0 cc mode mm k tr.erase) :
    keyBad dir uk c m tr.erase ∨ (keyLab dir k uk tr ∧ ∃ cc' u' mm' l0 a' o',
      ⟪cc, u, hmac(mm, k)⟫ = ⟪cc', u', hmac(mm', k)⟫ ∧ pairing L a' u' o' tr.erase ∧
        k.usage tr = skUsage dir l0 ∧ linkMatch l0 L tr.erase ∧ sentMac dir l0 cc' mode mm' k tr.erase) := by
  rcases hso with ⟨-, -, hc⟩ | ⟨hcl, hml, l0, hlm, hcu, hmu⟩
  · exact .inl (.inl hc)
  have hkl : keyLab dir k uk tr ∧ k.HasUsage (skUsage dir l0) tr ∧
      ((k.label tr).IsCorrupt tr.erase → keyBad dir uk c m tr.erase) := by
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

/-- A MAC whose message has neither reply shape. -/
theorem mac_other {tr : ProofTrace} {mm k : Bytes} (hmm : mm.Invariant tr) (hkI : k.Invariant tr)
    (hkey : k.Publishable tr ∨ ∀ K l a u o, k.usage tr ≠ ukUsage K l a u o)
    (hnot : ∀ d l, asduMac d l mm k tr.erase) : hmac(mm, k).Publishable tr := by
  refine hmac_pub' hmm hkI ?_
  rcases hkey with hp | hn
  · exact .inr hp
  · exact .inl ⟨fun K l a u o h => (hn K l a u o h).elim, fun d l _ => hnot d l⟩

theorem a3c_ok : RuleInvF A3_C_AR_Authentication_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Reply
  obtain ⟨⟨h1, h2, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h5⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h5 (by simp) σ.CSQ (by simp)
  obtain ⟨uk, -, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.CDSK_j_USR_O) (dir := pub "control") (.inl ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_C_AR_Authentication_Reply, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl, hcI, .inl ⟨rfl, _, _, rfl, hA⟩, hkey⟩
    · trivial
    · trivial
  goalR A3_C_AR_Authentication_Reply
  have hmac : (hmac(⟪σ.CSQ, A3_C_AR_Authentication_Reply.AC σ fr, σ.ASDU⟫, σ.CDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hcI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_C_AR_Authentication_Reply])⟩ (fun _ h => normal_mac hA h)
  refine ⟨⟨⟨?_, ?_, wfr_pub⟩, ⟨?_, ?_⟩⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a3cAgg_ok : RuleInvF A3_C_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Aggressive
  obtain ⟨⟨h1, h2, -⟩, -, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h1 (by simp) σ.cCSQ (by simp)
  have hi := tuple_args_publishable sig_known rfl h1 (by simp) σ.cinv (by simp)
  have hc := tuple_args_publishable sig_known rfl h1 (by simp) σ.cChal (by simp)
  obtain ⟨uk, -, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.CDSK_j_USR_O) (dir := pub "control") (.inl ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_C_AR_Authentication_Aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl, hcI, .inr ⟨rfl, _, _, rfl, hA⟩, hkey⟩
    · trivial
    · trivial
  goalR A3_C_AR_Authentication_Aggressive
  have hmac : (hmac(⟪pub "amode", h(σ.cCSQ), σ.cChal, σ.ASDU⟫, σ.CDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hcI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_C_AR_Authentication_Aggressive])⟩ (fun _ h => agg_mac h)
  refine ⟨⟨?_, ?_, wfr_pub⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a4c_ok : RuleInvF A4_receive_C_AC_of_ASDU (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_receive_C_AC_of_ASDU
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, h4⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, hIn⟩ := hprems
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_receive_C_AC_of_ASDU, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_receive_C_AC_of_ASDU], uk, σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => normal_sent hA h)⟩
    all_goals trivial
  goalR A4_receive_C_AC_of_ASDU
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a4cIdle_ok : RuleInvF A4_idle_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_idle_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, h4, ⟨-, hcI, hmI, hsk⟩, ⟨-, hpa, hlk⟩, h5, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_idle_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_idle_receive_C_AC_aggressive], uk, σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
    all_goals trivial
  goalR A4_idle_receive_C_AC_aggressive
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a4cWait_ok : RuleInvF A4_waiting_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h5, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  have ha := tuple_args_publishable sig_known rfl h2 (by simp) ⟪h(σ.CSQ), σ.USR, σ.CD⟫ (by simp)
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_waiting_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_waiting_receive_C_AC_aggressive], uk, σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
    all_goals trivial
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
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h6⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h6 (by simp) σ.CSQ (by simp)
  obtain ⟨uk, -, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_M_AR_Authentication_Reply, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl, hmI, .inl ⟨rfl, _, _, rfl, hA⟩, hkey⟩
    · trivial
    · trivial
  goalR A3_M_AR_Authentication_Reply
  have hmac : (hmac(⟪σ.CSQ, A3_M_AR_Authentication_Reply.AC σ fr, σ.ASDU⟫, σ.MDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hmI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_M_AR_Authentication_Reply])⟩ (fun _ h => normal_mac hA h)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a3mAgg_ok : RuleInvF A3_M_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_M_AR_Authentication_Aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, -, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.mCSQ (by simp)
  have hi := tuple_args_publishable sig_known rfl h3 (by simp) σ.cinv (by simp)
  have hc := tuple_args_publishable sig_known rfl h3 (by simp) σ.mChal (by simp)
  obtain ⟨uk, -, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_M_AR_Authentication_Aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl, hmI, .inr ⟨rfl, _, _, rfl, hA⟩, hkey⟩
    · trivial
    · trivial
  goalR A3_M_AR_Authentication_Aggressive
  have hmac : (hmac(⟪pub "amode", h(σ.mCSQ), σ.mChal, σ.ASDU⟫, σ.MDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hmI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_M_AR_Authentication_Aggressive])⟩ (fun _ h => agg_mac h)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

theorem a4m_ok : RuleInvF A4_receive_M_AC_of_ASDU (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_receive_M_AC_of_ASDU
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, h3⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, hIn⟩ := hprems
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_receive_M_AC_of_ASDU, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_receive_M_AC_of_ASDU], uk, σ.MDSK_j_USR_O, hUK, hmI,
        .inr ⟨rfl, rfl⟩,
        recv_key (.inr ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => normal_sent hA h)⟩
    all_goals trivial
  goalR A4_receive_M_AC_of_ASDU
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem a4mIdle_ok : RuleInvF A4_idle_receive_M_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_idle_receive_M_AC_aggressive
  obtain ⟨⟨h1, h2, -⟩, h3, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h4, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.mChal (by simp)
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_idle_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_idle_receive_M_AC_aggressive], uk, σ.MDSK_j_USR_O, hUK, hmI,
        .inr ⟨rfl, rfl⟩,
        recv_key (.inr ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
    all_goals trivial
  goalR A4_idle_receive_M_AC_aggressive
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem a4mWait_ok : RuleInvF A4_waiting_receive_M_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_M_AC_aggressive
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h4, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.mChal (by simp)
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_waiting_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_waiting_receive_M_AC_aggressive], uk, σ.MDSK_j_USR_O, hUK, hmI,
        .inr ⟨rfl, rfl⟩,
        recv_key (.inr ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
    all_goals trivial
  goalR A4_waiting_receive_M_AC_aggressive
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem aUserTimeout_ok : RuleInvF A_UserWaitForReply_Timeout (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A_UserWaitForReply_Timeout
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, h3⟩⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A_UserWaitForReply_Timeout, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A_UserWaitForReply_Timeout
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

/-! ### Keys under keys -/

/-- Session keys under an update key: the encryption is publishable. -/
theorem senc_sk {c m s K l a u o : Bytes} {tr : ProofTrace} (hc : c.Invariant tr) (hcl : c.label tr = cdLabel c K)
    (hcu : c.HasUsage (skUsage (pub "control") l) tr) (hm : m.Invariant tr) (hml : m.label tr = mdLabel m K)
    (hmu : m.HasUsage (skUsage (pub "monitor") l) tr) (hs : s.Publishable tr) (hk : ukI K l a u o tr)
    (hn : ∃ k', logged tr.erase (Action.NewSKs l K c k')) : senc(⟪c, m, s⟫, K).Publishable tr := by
  rw [esenc]
  have hmI : ⟪c, m, s⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by simp [hc, hm, hs.1])
  refine senc_publishable hmI hk.1 ?_
  rcases hk.2.2.1 with hu | hu
  · refine .inl ⟨?_, ?_⟩
    · refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, publishable_canFlow hs _⟩
      · rw [hcl, hk.2.1]; intro _ _ h; exact .inr h
      · rw [hml, hk.2.1]; intro _ _ h; exact .inr h
    · rw [hu]
      refine ⟨fun A hA => (ak_ne_uk hA.symm).elim, fun K' l' a' us' o' hK' c' m' s' he => ?_⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ukUsage_inj hK'
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨Bytes.wellFormed_of_invariant _ _ hc, hcl, Bytes.wellFormed_of_invariant _ _ hm, hml, hcu, hmu, hn⟩
  · have hkc : ∀ trL, tr.erase ≤ trL → Label.pub.IsCorrupt trL → (ukLabel K).IsCorrupt trL := by
      intro trL hL hp; have := hu trL hL hp; rwa [hk.2.1] at this
    have hcp : c.Publishable tr := ⟨hc, by rw [hcl]; intro trL hL hp; exact .inr (hkc trL hL hp)⟩
    have hmp : m.Publishable tr := ⟨hm, by rw [hml]; intro trL hL hp; exact .inr (hkc trL hL hp)⟩
    exact .inr ⟨tuple_pub (by simp) (by simp [hcp, hmp, hs]), ⟨hk.1, hu⟩⟩

/-- An update key under an authority key: the encryption is publishable. -/
theorem senc_ak {usr uk cd AK l o : Bytes} {tr : ProofTrace} (hu : isPub usr = true) (hk : ukI uk l AK usr o tr)
    (hcd : cd.Publishable tr) (ha : akI AK tr) :
    senc(⟪usr, uk, cd⟫, AK).Publishable tr := by
  rw [esenc]
  have hup := isPub_publishable hu tr
  have hmI : ⟪usr, uk, cd⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by simp [hup.1, hk.1, hcd.1])
  refine senc_publishable hmI ha.1 ?_
  rcases ha.2.2 with hus | hus
  · refine .inl ⟨?_, ?_⟩
    · refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨publishable_canFlow hup _, ?_, publishable_canFlow hcd _⟩
      rw [hk.2.1, ha.2.1]
      intro _ _ ⟨j, hj⟩
      exact .inr ⟨AK, j, hj⟩
    · rw [hus]
      refine ⟨fun A hA usr' uk' cd' he => ?_, fun K l a us o hK => (ak_ne_uk hK).elim⟩
      obtain rfl := akUsage_inj hA
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨hu, l, o, ukI_key hk⟩
  · have hkp : uk.Publishable tr := by
      refine ⟨hk.1, ?_⟩
      rw [hk.2.1]
      intro trL hL hp
      have := hus trL hL hp
      rw [ha.2.1] at this
      obtain ⟨j, hj⟩ := this
      exact .inr ⟨AK, j, hj⟩
    exact .inr ⟨tuple_pub (by simp) (by simp [hup, hkp, hcd]), ⟨ha.1, hus⟩⟩

/-- A publishable value whose label is `ukLabel` is corrupt. -/
theorem uk_corrupt {k : Bytes} {tr : ProofTrace} (hl : k.label tr = ukLabel k) (hp : (k.label tr).CanFlow Label.pub tr.erase) :
    (ukLabel k).IsCorrupt tr.erase := by
  have := corrupt_of_canFlow hp; rwa [hl] at this

/-- Received session keys under an outstation's update key. -/
theorem sk_received {c m s K oid : Bytes} {tr : ProofTrace} (hp : senc(⟪c, m, s⟫, K).Publishable tr)
    (hk : outK oid K tr) :
    c.Invariant tr ∧ m.Invariant tr ∧ sessOk K c m (linkO oid) tr ∧
      ((ukLabel K).IsCorrupt tr.erase ∨ ∃ l a u o o' m', logged tr.erase (Action.NewSKs l K c m') ∧
        pairing l a u o tr.erase ∧ pairing (linkO oid) a u o' tr.erase ∧ (o' = o ∨ o' = u)) := by
  rw [esenc] at hp
  obtain ⟨hmI, hok⟩ := senc_inv hp
  have hcI := tuple_args_Invariant sig_known rfl hmI c (by simp)
  have hmI' := tuple_args_Invariant sig_known rfl hmI m (by simp)
  obtain ⟨hKI, hKu, hKs⟩ := hk
  have hKpc : K.Publishable tr → (ukLabel K).IsCorrupt tr.erase := by
    intro hKp
    rcases hKs with hc | ⟨l, a, u, o, o', hU, -, -⟩
    · exact hc
    · exact uk_corrupt hU.2.1 hKp.2
  have hplain : K.Publishable tr → ⟪c, m, s⟫.Publishable tr := by
    intro hKp
    rcases hok with ⟨hflow, -⟩ | ⟨hmp, -⟩
    · exact ⟨hmI, Label.canFlow_trans _ _ _ _ hflow hKp.2⟩
    · exact hmp
  have hfromPub : K.Publishable tr → c.Invariant tr ∧ m.Invariant tr ∧ sessOk K c m (linkO oid) tr ∧
      ((ukLabel K).IsCorrupt tr.erase ∨ ∃ l a u o o' m', logged tr.erase (Action.NewSKs l K c m') ∧
        pairing l a u o tr.erase ∧ pairing (linkO oid) a u o' tr.erase ∧ (o' = o ∨ o' = u)) := by
    intro hKp
    have hpl := hplain hKp
    have hc := hKpc hKp
    exact ⟨hcI, hmI', .inl ⟨tuple_args_publishable sig_known rfl hpl (by simp) c (by simp),
      tuple_args_publishable sig_known rfl hpl (by simp) m (by simp), hc⟩, .inl hc⟩
  have hfromCorrupt : (ukLabel K).IsCorrupt tr.erase → c.label tr = cdLabel c K → m.label tr = mdLabel m K →
      c.Invariant tr ∧ m.Invariant tr ∧ sessOk K c m (linkO oid) tr ∧
      ((ukLabel K).IsCorrupt tr.erase ∨ ∃ l a u o o' m', logged tr.erase (Action.NewSKs l K c m') ∧
        pairing l a u o tr.erase ∧ pairing (linkO oid) a u o' tr.erase ∧ (o' = o ∨ o' = u)) := by
    intro hc hcl hml
    have hcp : c.Publishable tr :=
      ⟨hcI, by rw [hcl]; intro trL hL _; exact .inr ((ukLabel K).isCorrupt_mono _ _ hL hc)⟩
    have hmp : m.Publishable tr :=
      ⟨hmI', by rw [hml]; intro trL hL _; exact .inr ((ukLabel K).isCorrupt_mono _ _ hL hc)⟩
    exact ⟨hcI, hmI', .inl ⟨hcp, hmp, hc⟩, .inl hc⟩
  rcases hKu with hKp | ⟨l, a, u, o, hu⟩
  · exact hfromPub hKp
  rcases hu with hu | hu
  rotate_left
  · exact hfromPub ⟨hKI, hu⟩
  rcases hok with ⟨-, hep⟩ | ⟨-, hKp⟩
  rotate_left
  · exact hfromPub hKp
  rw [hu] at hep
  obtain ⟨-, hcl, -, hml, hcu, hmu, m', hn⟩ := hep.2 K l a u o rfl c m s rfl
  rcases hKs with hc | ⟨l', a', u', o', o'', hU, hpo, ho⟩
  · exact hfromCorrupt hc hcl hml
  · rcases hU.2.2.1 with hu' | hu'
    · rw [hu] at hu'
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := ukUsage_inj hu'
      exact ⟨hcI, hmI', .inr ⟨hcl, hml, l, ⟨a, u, o, o'', hU.2.2.2.1, hpo, ho⟩, hcu, hmu⟩,
        .inr ⟨l, a, u, o, o'', m', hn, hU.2.2.2.1, hpo, ho⟩⟩
    · exact hfromCorrupt (uk_corrupt hU.2.1 hu') hcl hml

/-- A received update key under an authority key. -/
theorem uk_received {usr uk cd AK : Bytes} {tr : ProofTrace}
    (hp : senc(⟪usr, uk, cd⟫, AK).Publishable tr) (ha : akI AK tr) :
    uk.Invariant tr ∧ (uk.Publishable tr ∨ ∃ l o, uk.HasUsage (ukUsage uk l AK usr o) tr) ∧
      ((ukLabel uk).IsCorrupt tr.erase ∨ ∃ l o, ukI uk l AK usr o tr) := by
  rw [esenc] at hp
  obtain ⟨hmI, hok⟩ := senc_inv hp
  have hukI := tuple_args_Invariant sig_known rfl hmI uk (by simp)
  have hany : AK.Publishable tr → (ukLabel uk).IsCorrupt tr.erase := by
    intro hAp
    have := corrupt_of_canFlow hAp.2
    rw [ha.2.1] at this
    obtain ⟨j, hj⟩ := this
    exact .inr ⟨AK, j, hj⟩
  rcases hok with ⟨hflow, hep⟩ | ⟨hmp, hAp⟩
  · rcases ha.2.2 with hus | hus
    · rw [hus] at hep
      obtain ⟨-, l, o, -, hl, hu, hpa, hn⟩ := hep.1 AK rfl usr uk cd rfl
      exact ⟨hukI, .inr ⟨l, o, hu⟩, .inr ⟨l, o, hukI, hl, hu, hpa, hn⟩⟩
    · have hAp : AK.Publishable tr := ⟨ha.1, hus⟩
      have hmp : ⟪usr, uk, cd⟫.Publishable tr := ⟨hmI, Label.canFlow_trans _ _ _ _ hflow hAp.2⟩
      exact ⟨hukI, .inl (tuple_args_publishable sig_known rfl hmp (by simp) uk (by simp)), .inl (hany hAp)⟩
  · exact ⟨hukI, .inl (tuple_args_publishable sig_known rfl hmp (by simp) uk (by simp)), .inl (hany hAp)⟩

def s3L (σ : S3_SKC_session_key_change.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => cdLabel v σ.UK_i_USR_O, skUsage (pub "control") σ.linkid)
  else if i = 1 then (fun v => mdLabel v σ.UK_i_USR_O, skUsage (pub "monitor") σ.linkid) else noL

theorem s3_ok : RuleInvF S3_SKC_session_key_change s3L := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S3_SKC_session_key_change
  obtain ⟨⟨h1, h2, -⟩, ⟨-, hpa, hlk⟩, ⟨a, u, o, hk⟩, h3⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.KSQ (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro x hx
    simp only [S3_SKC_session_key_change, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals try trivial
    show srcOk σ.linkid σ.UK_i_USR_O tr
    rw [hlk]
    exact .inr ⟨_, a, u, o, o, hk.2.2.2.2, hk.2.2.2.1, hk.2.2.2.1, .inl rfl⟩
  goalR S3_SKC_session_key_change
  have he := Trace.erase.mono _ _ hle
  have f0 := lift3 hle (hfr 0 (by decide))
  have f1 := lift3 hle (hfr 1 (by decide))
  have f2 : fr[2].Publishable tr' := fresh_pub (lift3 hle (hfr 2 (by decide)))
  have hl0 : fr[0].label tr' = cdLabel fr[0] σ.UK_i_USR_O := f0.2.1
  have hl1 : fr[1].label tr' = mdLabel fr[1] σ.UK_i_USR_O := f1.2.1
  have hu0 : fr[0].HasUsage (skUsage (pub "control") σ.linkid) tr' := f0.2.2
  have hu1 : fr[1].HasUsage (skUsage (pub "monitor") σ.linkid) tr' := f1.2.2
  have hk' := ukI_later hle hk
  rw [← hlk] at hk'
  have hn : ∃ k', logged tr'.erase (Action.NewSKs σ.linkid σ.UK_i_USR_O fr[0] k') :=
    ⟨fr[1], tr.length, actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> first | rfl | exact ⟨rfl, rfl⟩)⟩
  have hsk : sessKeysOk (linkU σ.uid) (pub "OK") fr[0] fr[1] tr' := by
    refine ⟨pub_publishable _ _, f0.1, f1.1, fun _ => ⟨σ.UK_i_USR_O, ⟨tr.length, ?_⟩, .inr ⟨hl0, hl1, σ.linkid, ?_, hu0, hu1⟩⟩⟩
    · rw [← hlk]
      exact actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> first | rfl | exact ⟨rfl, rfl⟩)
    · rw [← hlk]
      exact ⟨_, _, _, _, pairing_later he hpa, pairing_later he hpa, .inl rfl⟩
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, hsk, ⟨_, f0.1, hl0⟩, ⟨_, f1.1, hl1⟩⟩, ?_⟩
  all_goals first
    | autoP
    | (with_reducible apply tp3) <;> first | autoP | exact senc_sk f0.1 hl0 hu0 f1.1 hl1 hu1 (by autoP) hk' hn⟩

theorem s4_ok : RuleInvF S4_SKS_session_key_status (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S4_SKS_session_key_status
  obtain ⟨⟨h1, h2, h3, -⟩, h4, h5, ⟨-, -, hlk⟩, hok, hIn⟩ := hprems
  have hm := tuple_args_publishable sig_known rfl h3 (by simp) σ.mCSQ (by simp)
  have hsenc := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hcI, hmI, hso, hsrc⟩ := sk_received hsenc hok
  have hSI := inv_of_pub hIn
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S4_SKS_session_key_status, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · show srcOk σ.linkid σ.UK_i_USR_O tr
      rw [hlk]
      rcases hok.2.2 with hc | ⟨l, a, u, o, o', hU, hpo, ho⟩
      · exact .inl hc
      · exact .inr ⟨l, a, u, o, o', hU.2.2.2.2, hU.2.2.2.1, hpo, ho⟩
    · refine ⟨?_, ?_⟩
      · rcases hso with ⟨-, -, hc⟩ | ⟨hcl, hml, -⟩
        · exact .inr hc
        · exact .inl ⟨hcI, hcl, hmI, hml⟩
      · rw [hlk]
        exact hsrc
  goalR S4_SKS_session_key_status
  have he := Trace.erase.mono _ _ hle
  have hsk : sessKeysOk (linkO σ.oid) (pub "OK") σ.CDSK_j_USR_O σ.MDSK_j_USR_O tr' := by
    refine ⟨pub_publishable _ _, Bytes.Invariant.mono_fast _ _ _ hle hcI, Bytes.Invariant.mono_fast _ _ _ hle hmI,
      fun _ => ⟨σ.UK_i_USR_O, ⟨tr.length, ?_⟩, sessOk_later hle hcI hmI hso⟩⟩
    rw [← hlk]
    exact actionAt_of_loggedAt hlog (by simp [S4_SKS_session_key_status])
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  have hsencN : ∀ x y : Bytes, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, S4_SKS_session_key_status.SKSM_j σ fr⟫,
      σ.UK_i_USR_O) ≠ ⟪x, y⟫ := by
    intro x y h
    rw [esenc, tuple_cons sig_known rfl] at h
    exact absurd (node_inj h).1 (by decide)
  have hsencP : isPub (senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, S4_SKS_session_key_status.SKSM_j σ fr⟫,
      σ.UK_i_USR_O)) = false := by
    rw [esenc]; simp [isPub, bytes_disjoint.lit_node]
  have hmacS : (hmac(S4_SKS_session_key_status.SKCM_j σ fr, σ.MDSK_j_USR_O)).Publishable tr' := by
    refine mac_other (inv_of_pub (Bytes.Publishable.mono_fast _ _ _ hle hIn)) (Bytes.Invariant.mono_fast _ _ _ hle hmI) ?_ ?_
    · rcases hkey with hp | ⟨l0, hu, -⟩
      · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
      · right; intro K l a u o h
        rw [← Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hmI), hu] at h
        exact uk_ne_sk h.symm
    · intro d l
      refine ⟨fun c ac asdu hm' hp => ?_, fun c ch asdu hm' _ => ?_⟩
      · have ht := tuple_inj sig_known rfl (by simp) hm'
        simp only [List.cons.injEq, and_true] at ht
        rw [← ht.2.2, hsencP] at hp
        cases hp
      · exact (hsencN _ _ (t3_t4 hm').2.2).elim
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, hsk⟩, ?_⟩
  all_goals first | autoP | autoI⟩

def u3L (σ : U3_U4_U5_new_update_key.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=
  if i = 1 then (fun v => ukLabel v, fun v => ukUsage v σ.linkid σ.AK σ.USR σ.OSID)
  else (fun _ => Label.pub, fun _ => Usage.nothing)

theorem u3_ok : RuleInvU U3_U4_U5_new_update_key u3L := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U3_U4_U5_new_update_key
  obtain ⟨⟨h1, h2, -⟩, ⟨ha, hpa, hlk⟩, -, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl hIn (by simp) σ.KSQ (by simp)
  have hb := tuple_args_publishable sig_known rfl hIn (by simp) σ.CD_b (by simp)
  have g1 := hfr 1 (by decide)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [U3_U4_U5_new_update_key, List.mem_singleton] at ha
    subst ha
    exact ⟨g1.1, g1.2.1⟩
  goalR U3_U4_U5_new_update_key
  have g1' := lift3 hle g1
  have hU : ukI fr[1] σ.linkid σ.AK σ.USR σ.OSID tr' :=
    ⟨g1'.1, g1'.2.1, g1'.2.2, pairing_later (Trace.erase.mono _ _ hle) hpa,
      tr.length, actionAt_of_loggedAt hlog (by simp [U3_U4_U5_new_update_key] <;> rfl)⟩
  have f0 : fr[0].Publishable tr' := fresh_pub (lift3 hle (hfr 0 (by decide)))
  have ha' := akI_later hle ha
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, ⟨?_, ?_, fun x K hx => ?_⟩, ⟨_, _, _, hU⟩⟩, ?_⟩
  · autoP
  · autoP
  · autoP
  · autoP
  · obtain ⟨-, rfl⟩ := hmac_inj hx
    rw [hlk] at hU
    exact ⟨_, _, _, hU⟩
  · refine tp3 f0 (tp3 (by autoP) (by autoP) (senc_ak hwf.2.2.2.2.2.2.1 hU (by autoP) ha')) ?_
    refine hmac_pub' (inv_of_pub (by autoP)) hU.1 ?_
    rcases hU.2.2.1 with hus | hus
    · refine .inl ⟨fun K l a u o hu x y z w hm => ?_, fun d l h => (uk_ne_sk (hus.symm.trans h)).elim⟩
      obtain ⟨-, -, -, -, rfl⟩ := ukUsage_inj (hus.symm.trans hu)
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      exact .inl this.1.symm
    · exact .inr ⟨hU.1, hus⟩⟩

def initL (σ : Initial_key_pre_distribution.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=
  if i = 0 then (fun v => ukLabel v, fun v => ukUsage v (shiftFresh v 7) σ.AK σ.USR σ.OUTSTATION)
  else (fun _ => Label.pub, fun _ => Usage.nothing)

theorem init_ok : RuleInvU Initial_key_pre_distribution initL := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR Initial_key_pre_distribution
  have g0 := hfr 0 (by decide)
  have p0 := (hpos 0 (by decide)).2
  have p1 := (hpos 1 (by decide)).2
  have p2 := (hpos 2 (by decide)).2
  have p7 := (hpos 7 (by decide)).2
  have hL : 8 ≤ tr.length := by
    have := freshAt_wellFormed (p7 ▸ Bytes.wellFormed_of_invariant _ _ (hfr 7 (by decide)).1)
    have : tr.length - 8 + 7 < tr.length := this
    omega
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Initial_key_pre_distribution, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · exact ⟨by omega, fun x y hm => by simp [Initial_key_pre_distribution] at hm; exact hm⟩
    · exact ⟨g0.1, g0.2.1⟩
  goalR Initial_key_pre_distribution
  have hlink : fr[7] = freshAt (tr.length - 1) :=
    p7.trans (congrArg freshAt (show tr.length - 8 + 7 = tr.length - 1 by omega))
  have hpa : pairing fr[7] σ.AK σ.USR σ.OUTSTATION tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [Initial_key_pre_distribution]),
      actionAt_of_loggedAt hlog (by simp [Initial_key_pre_distribution]), hlink⟩
  have hsh : shiftFresh fr[0] 7 = fr[7] :=
    (congrArg (shiftFresh · 7) p0).trans ((shiftFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 8 + 0 + 7 = tr.length - 8 + 7 by omega)).trans p7.symm))
  have hu6 : linkU fr[1] = fr[7] :=
    (congrArg (shiftFresh · 6) p1).trans ((shiftFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 8 + 1 + 6 = tr.length - 8 + 7 by omega)).trans p7.symm))
  have ho5 : linkO fr[2] = fr[7] :=
    (congrArg (shiftFresh · 5) p2).trans ((shiftFresh_freshAt _ _).trans
      ((congrArg freshAt (show tr.length - 8 + 2 + 5 = tr.length - 8 + 7 by omega)).trans p7.symm))
  have g0' := lift3 hle g0
  have hus : fr[0].HasUsage (ukUsage fr[0] (shiftFresh fr[0] 7) σ.AK σ.USR σ.OUTSTATION) tr' := g0'.2.2
  rw [hsh] at hus
  have hU : ukI fr[0] fr[7] σ.AK σ.USR σ.OUTSTATION tr' :=
    ⟨g0'.1, g0'.2.1, hus, hpa, tr.length,
      actionAt_of_loggedAt hlog (by simp [Initial_key_pre_distribution] <;> first | rfl | exact ⟨rfl, rfl⟩)⟩
  have ha' := akI_later hle hprems
  have hpaU : pairing (linkU fr[1]) σ.AK σ.USR σ.OUTSTATION tr'.erase := by rw [hu6]; exact hpa
  have hpaO : pairing (linkO fr[2]) σ.AK σ.USR σ.OUTSTATION tr'.erase := by rw [ho5]; exact hpa
  have hUU : ukI fr[0] (linkU fr[1]) σ.AK σ.USR σ.OUTSTATION tr' := by rw [hu6]; exact hU
  refine ⟨⟨?_, ?_, wfr_pub⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨ha', hpa, hu6.symm⟩, ⟨ha', hpa, ho5.symm⟩, ⟨_, _, _, hUU⟩,
    ⟨hU.1, .inr ⟨_, _, _, _, hU.2.2.1⟩, .inr ⟨_, _, _, _, _, hU, hpaO, .inl rfl⟩⟩,
    ⟨?_, ?_, ?_, fun h => absurd (pub_eq_pub.1 h) (by decide)⟩,
    ⟨?_, ?_, ?_, fun h => absurd (pub_eq_pub.1 h) (by decide)⟩, ?_, ?_, ?_, ⟨_, _, _, hU⟩⟩
  all_goals first | autoP | autoI⟩

theorem u6_ok : RuleInvF U6_UKCC_Update_Key_Change_Confirmation (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U6_UKCC_Update_Key_Change_Confirmation
  obtain ⟨⟨h1, h2, h3, -⟩, h4, ⟨ha, hpa, hlk⟩, h5, hIn⟩ := hprems
  have hukc := tuple_args_publishable sig_known rfl hIn (by simp) _ List.mem_cons_self
  have hmacu := tuple_args_publishable sig_known rfl hIn (by simp) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsenc := tuple_args_publishable sig_known rfl hukc (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hUI, hUu, hUs⟩ := uk_received hsenc ha
  have hsrc : (ukLabel σ.UK_i_USR_O).IsCorrupt tr.erase ∨
      ∃ l o, ukI σ.UK_i_USR_O l σ.AK σ.USR o tr ∧ (σ.OSID = o ∨ σ.OSID = σ.USR) := by
    rcases hUs with hc | ⟨l, o, hU⟩
    · exact .inl hc
    rcases hmac_inv hmacu with hm | hkp
    · rcases hU.2.2.1 with hus | hus
      · exact .inr ⟨l, o, hU, hm.1 _ _ _ _ _ hus _ _ _ _ rfl⟩
      · exact .inl (uk_corrupt hU.2.1 hus)
    · exact .inl (uk_corrupt hU.2.1 hkp.2)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha'
    simp only [U6_UKCC_Update_Key_Change_Confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · trivial
    · show srcOk σ.linkid σ.UK_i_USR_O tr
      rcases hsrc with hc | ⟨l, o, hU, ho⟩
      · exact .inl hc
      · exact .inr ⟨l, σ.AK, σ.USR, o, σ.OSID, hU.2.2.2.2, hU.2.2.2.1, hpa, ho⟩
  goalR U6_UKCC_Update_Key_Change_Confirmation
  have he := Trace.erase.mono _ _ hle
  have hout : outK σ.oid σ.UK_i_USR_O tr' := by
    refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hUI, ?_, ?_⟩
    · rcases hUu with hp | ⟨l, o, hu⟩
      · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
      · exact .inr ⟨l, σ.AK, σ.USR, o, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ hUI) hle hu⟩
    · rcases hsrc with hc | ⟨l, o, hU, ho⟩
      · exact .inl ((ukLabel _).isCorrupt_mono _ _ he hc)
      · refine .inr ⟨l, σ.AK, σ.USR, o, σ.OSID, ukI_later hle hU, ?_, ho⟩
        rw [← hlk]
        exact pairing_later he hpa
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hout⟩, ?_⟩
  all_goals try autoP
  refine hmac_pub' (by autoI) hout.1 ?_
  rcases hUu with hp | ⟨l, o, hu⟩
  · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle hp)
  · rcases hu with hu | hu
    · have hu2 : σ.UK_i_USR_O.usage tr' = ukUsage σ.UK_i_USR_O l σ.AK σ.USR o :=
        (Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hUI)).symm.trans hu
      refine .inl ⟨fun K l' a u o' hu' x y z w hm => ?_, fun d l' h => (uk_ne_sk (hu2.symm.trans h)).elim⟩
      rw [hu2] at hu'
      obtain ⟨-, -, -, rfl, -⟩ := ukUsage_inj hu'
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      exact .inr this.1.symm
    · exact .inr (Bytes.Publishable.mono_fast _ _ _ hle ⟨hUI, hu⟩)⟩

theorem u7_ok : RuleInvF U7_receive_UKCC_from_Outstation (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR U7_receive_UKCC_from_Outstation
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, hw⟩, ⟨-, -, hlk⟩, -⟩ := hprems
  obtain ⟨a, u, o, hU⟩ := hw _ _ rfl
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro x hx
    simp only [U7_receive_UKCC_from_Outstation, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · trivial
    · show srcOk σ.linkid σ.UK_i_USR_O tr
      rw [hlk]
      exact .inr ⟨_, a, u, o, o, hU.2.2.2.2, hU.2.2.2.1, hU.2.2.2.1, .inl rfl⟩
  goalR U7_receive_UKCC_from_Outstation
  exact ⟨⟨by autoP, by autoP, wfr_pub⟩, ⟨a, u, o, ukI_later hle hU⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨_, u3_ok⟩
    | exact ⟨_, init_ok⟩
    | exact ⟨_, ukReveal_ok.toU⟩
    | exact ⟨_, cdskReveal_ok.toU⟩
    | exact ⟨_, mdskReveal_ok.toU⟩
    | exact ⟨_, akReveal_ok.toU⟩
    | exact ⟨_, authorityKey_ok⟩
    | exact ⟨_, countUp_ok.toU⟩
    | exact ⟨_, a2c_ok.toU⟩
    | exact ⟨_, a2m_ok.toU⟩
    | exact ⟨_, s3_ok.toU⟩
    | exact ⟨_, s4_ok.toU⟩
    | exact ⟨_, u2_ok.toU⟩
    | exact ⟨_, s5_ok.toU⟩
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
    | exact ⟨_, u6_ok.toU⟩
    | exact ⟨_, u7_ok.toU⟩

/-! ## The lemmas -/

/-- **`update_key_secrecy`**, proven with Bob DyLean's methodology: a new update key has the label
    `ukLabel`, so a known one was revealed, or an authority key was. -/
theorem update_key_secrecy_proof : update_key_secrecy := by
  intro tr h _ _ hnoak id uk i ⟨hnor, hnew⟩ ⟨j, hK⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hI, hL⟩ := act_inv hinv hnew
  obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hI),
    hL] at hKc
  rcases hKc with ⟨r, hr⟩ | ⟨ak, r, hr⟩
  · exact hnor ⟨r, hr⟩
  · exact hnoak ⟨ak, r, hr⟩

/-- **`sessionkey_secrecy_outst`**, proven with Bob DyLean's methodology: the session keys an
    outstation received under its update key have labels that name it (`sk_received`), unless the
    update key is corrupt; so a known session key was revealed, or the update key or an authority
    key was. -/
theorem sessionkey_secrecy_outst_proof : sessionkey_secrecy_outst := by
  intro tr h _ _ hnoak id uk c m i ⟨hnor, hnoc, hnom, hs⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  have hbad : ¬ (ukLabel uk).IsCorrupt trP.erase := by
    rintro (⟨r, hr⟩ | ⟨ak, r, hr⟩)
    · exact hnor ⟨r, hr⟩
    · exact hnoak ⟨ak, r, hr⟩
  rcases hS with ⟨hcI, hcl, hmI, hml⟩ | hc
  · refine ⟨fun ⟨j, hK⟩ => ?_, fun ⟨j, hK⟩ => ?_⟩
    · obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hcI),
        hcl] at hKc
      rcases hKc with ⟨r, hr⟩ | hu
      · exact hnoc ⟨r, hr⟩
      · exact hbad hu
    · obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmI),
        hml] at hKc
      rcases hKc with ⟨r, hr⟩ | hu
      · exact hnom ⟨r, hr⟩
      · exact hbad hu
  · exact (hbad ((ukLabel uk).isCorrupt_mono _ _ (prefix_erase_le trP i) hc)).elim

/-- Two links of a pairing `(a, u, o)` and `(a, u, o')` with `o' = o ∨ o' = u` are one: the second
    case would make `u` its own outstation (`USR_and_OutstationID_distinct`), the first logs
    `Unique(<a, u, o>)` twice (`Unique_Pairings_id`). -/
theorem link_eq {tr : ExecTrace} (hres : Restrictions tr) {l l' a u o o' : Bytes}
    (h1 : pairing l' a u o tr) (h2 : pairing l a u o' tr) (ho : o' = o ∨ o' = u) : l = l' := by
  obtain ⟨j', hj', -, rfl⟩ := h1
  obtain ⟨j, hj, hd, rfl⟩ := h2
  rcases ho with rfl | rfl
  · rw [hres.2.1 _ j j' ⟨hj, hj'⟩]
  · exact ((hres.2.2.1 _ _ j hd).1 ⟨j, _, hd⟩).elim

/-- An update key that is corrupt before `i`: revealed before `i`, or an authority key revealed. -/
theorem uk_not_corrupt {trP : ProofTrace} {i : Nat} {uk : Bytes}
    (hnoak : ¬∃ ak r, ActionAt trP.erase r (LAction.user (Action.AuthorityKeyReveal ak)))
    (hnor : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.UpdateKeyReveal uk)) ∧ r < i)
    (hc : (ukLabel uk).IsCorrupt (trP.prefix i).erase) : False := by
  rw [Trace.erase_prefix] at hc
  rcases hc with ⟨r, hr⟩ | ⟨ak, r, hr⟩
  · exact hnor ⟨r, (actionAt_prefix hr).2, (actionAt_prefix hr).1⟩
  · exact hnoak ⟨ak, r, (actionAt_prefix hr).2⟩

/-- **`update_key_sourced`**, proven with Bob DyLean's methodology: an update key that a step uses
    for its link is the update key of a link of the same pairing (the user's own, or, for an
    outstation, the one it received under its authority key, whose MAC names the pairing's
    outstation or user), unless it is corrupt; the restrictions make the two links one. -/
theorem update_key_sourced_proof : update_key_sourced := by
  intro tr h _ hres hnoak id uk i ⟨hnor, hs⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  rcases hS with hc | ⟨l', a, u, o, o', ⟨j, hj⟩, h1, h2, ho⟩
  · exact (uk_not_corrupt hnoak hnor hc).elim
  · have he := prefix_erase_le trP i
    obtain rfl := link_eq hres (pairing_later he h1) (pairing_later he h2) ho
    rw [Trace.erase_prefix] at hj
    exact ⟨j, (actionAt_prefix hj).1, (actionAt_prefix hj).2⟩

/-- **`sessionkeys_sourced`**, proven with Bob DyLean's methodology: session keys that an outstation
    received under its update key were made for the update key's link (the encryption predicate of
    an update key names its link's `NewSKs`), unless the update key is corrupt; that link is the
    outstation's by the restrictions. -/
theorem sessionkeys_sourced_proof : sessionkeys_sourced := by
  intro tr h _ hres hnoak linkid uk c m i ⟨hnor, hs⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, -, hS⟩ := act_inv hinv hs
  rcases hS with hc | ⟨l', a, u, o, o', m', ⟨j, hj⟩, h1, h2, ho⟩
  · exact (uk_not_corrupt hnoak hnor hc).elim
  · have he := prefix_erase_le trP i
    obtain rfl := link_eq hres (pairing_later he h1) (pairing_later he h2) ho
    rw [Trace.erase_prefix] at hj
    exact ⟨j, m', (actionAt_prefix hj).1, (actionAt_prefix hj).2⟩

theorem prefix_len {trP : ProofTrace} {i : Nat} {a : LAction Action} (h : ActionAt trP.erase i a) :
    (trP.prefix i).length = i := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt ri i _ hri
  rw [Trace.length_erase] at this
  rw [Trace.length_prefix]
  omega

/-- A link's pairing has one user and one outstation: its initial step logs one `Distinct`. -/
theorem pairing_fun {trP : ProofTrace} (hinv : trP.Invariant) {l a u o a' u' o' : Bytes}
    (h1 : pairing l a u o trP.erase) (h2 : pairing l a' u' o' trP.erase) : u = u' ∧ o = o' := by
  obtain ⟨j, -, hd, hl⟩ := h1
  obtain ⟨j', -, hd', hl'⟩ := h2
  obtain ⟨ri, hri, -, hp, hu⟩ := act_inv hinv hd
  obtain ⟨ri', hri', hm', hp', -⟩ := act_inv hinv hd'
  rw [prefix_len hd] at hp
  rw [prefix_len hd'] at hp'
  have := freshAt_inj (hl.symm.trans hl')
  obtain rfl : j = j' := by omega
  obtain rfl := eventLoggedAt_unique hri hri'
  obtain ⟨rfl, rfl⟩ := hu u' o' hm'
  exact ⟨rfl, rfl⟩

/-- A reply's mode is determined by its MAC message's shape. -/
theorem shape_unique {mode mode' c m : Bytes} (h1 : shapeOk mode c m) (h2 : shapeOk mode' c m) : mode = mode' := by
  rcases h1 with ⟨rfl, ac, asdu, rfl, hp⟩ | ⟨rfl, ch, asdu, rfl, hp⟩ <;>
    rcases h2 with ⟨rfl, ac', asdu', hm, hp'⟩ | ⟨rfl, ch', asdu', hm, hp'⟩
  · rfl
  · exact (normal_not_agg hp hm).elim
  · exact (agg_not_normal hp' hm).elim
  · rfl

/-- A key that is corrupt before `i` contradicts the lemmas' hypotheses. -/
theorem keyBad_false {trP : ProofTrace} {i : Nat} {dir uk cdsk mdsk : Bytes}
    (hnoak : ¬∃ ak r, ActionAt trP.erase r (LAction.user (Action.AuthorityKeyReveal ak)))
    (huk : ¬∃ kr, ActionAt trP.erase kr (LAction.user (Action.UpdateKeyReveal uk)) ∧ kr < i)
    (hc : dir = pub "control" → ¬∃ skr, ActionAt trP.erase skr (LAction.user (Action.CDSKReveal cdsk)) ∧ skr < i)
    (hm : dir = pub "monitor" → ¬∃ skr, ActionAt trP.erase skr (LAction.user (Action.MDSKReveal mdsk)) ∧ skr < i)
    (hbad : keyBad dir uk cdsk mdsk (trP.prefix i).erase) : False := by
  rw [Trace.erase_prefix] at hbad
  rcases hbad with (⟨r, hr⟩ | ⟨ak, r, hr⟩) | ⟨hd, r, hr⟩ | ⟨hd, r, hr⟩
  · exact huk ⟨r, (actionAt_prefix hr).2, (actionAt_prefix hr).1⟩
  · exact hnoak ⟨ak, r, (actionAt_prefix hr).2⟩
  · exact hc hd ⟨r, (actionAt_prefix hr).2, (actionAt_prefix hr).1⟩
  · exact hm hd ⟨r, (actionAt_prefix hr).2, (actionAt_prefix hr).1⟩

/-- **`asdu_aliveness`**, proven with Bob DyLean's methodology: a received reply's MAC under an
    uncorrupted session key names a reply that the session key's link sent; that link is the
    receiver's (the restrictions), and its pairing's user is the receiver's (`pairing_fun`). -/
theorem asdu_aliveness_proof : asdu_aliveness := by
  intro tr h _ hres hnoak linkid ar mode dir i ⟨hcond, hA⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, cdsk, mdsk, hmem, uk, k, ⟨jk, hjk⟩, -, -, hcase⟩ := act_inv hinv hA
  have hU := hcond cdsk mdsk ⟨ri, hri, hmem⟩
  rw [Trace.erase_prefix] at hjk
  have huk := hU.1 uk jk (actionAt_prefix hjk).2
  have he := prefix_erase_le trP i
  rcases hcase with hbad | ⟨-, c, u, m, l0, a, o, rfl, hpa, -, hlm, l', u', a', o'', ⟨js, hjs⟩, hlm', hpa'⟩
  · exact (keyBad_false hnoak huk hU.2.1 hU.2.2 hbad).elim
  obtain ⟨a1, u1, o1, o1', p1, p2, ho1⟩ := hlm
  obtain ⟨a2, u2, o2, o2', q1, q2, ho2⟩ := hlm'
  obtain rfl := link_eq hres (pairing_later he p1) (pairing_later he p2) ho1
  obtain rfl := link_eq hres (pairing_later he q1) (pairing_later he q2) ho2
  obtain ⟨rfl, -⟩ := pairing_fun hinv (pairing_later he hpa) (pairing_later he hpa')
  rw [Trace.erase_prefix] at hjs
  exact ⟨js, (actionAt_prefix hjs).2, (actionAt_prefix hjs).1⟩

/-- **`asdu_agreement_implies_mode_agreement`**, proven with Bob DyLean's methodology: a sent reply
    with the same `AR` has the same MAC, so the same session key, whose usage names the direction and a
    link that matches the sender's; the restrictions make the links one, and the MAC message's shape
    gives the mode. -/
theorem asdu_agreement_implies_mode_agreement_proof : asdu_agreement_implies_mode_agreement := by
  intro tr h _ hres hnoak linkid ar mode dir linkid2 mode2 dir2 i j ⟨hcond, hA, hS, hji⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, cdsk, mdsk, hmem, uk, k, ⟨jk, hjk⟩, hkI, hdir, hcase⟩ := act_inv hinv hA
  have hU := hcond cdsk mdsk ⟨ri, hri, hmem⟩
  rw [Trace.erase_prefix] at hjk
  have huk := hU.1 uk jk (actionAt_prefix hjk).2
  have he := prefix_erase_le trP i
  rcases hcase with hbad | ⟨hkl, c, u, m, l0, a, o, rfl, hpa, hku, hlm, l', u', a', o'', ⟨js, hjs⟩, hlm', -⟩
  · exact (keyBad_false hnoak huk hU.2.1 hU.2.2 hbad).elim
  -- the sent reply's MAC
  obtain ⟨-, -, -, c2, u2, m2, k2, har, hk2I, hsh2, hkey2⟩ := act_inv hinv hS
  have ht := tuple_inj sig_known rfl (by simp) har
  simp only [List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl, hmac⟩ := ht
  obtain ⟨rfl, rfl⟩ := hmac_inj hmac
  -- the session key is not publishable before `i`
  have hnp : ¬ k.Publishable (trP.prefix j) := by
    intro hkp
    have hc := corrupt_of_canFlow hkp.2
    rw [Bytes.label.mono _ _ _ (Trace.prefix.mono_index trP j i (by omega))
      (Bytes.wellFormed_of_invariant _ _ hkp.1)] at hc
    have hej := Trace.erase.mono _ _ (Trace.prefix.mono_index trP j i (by omega))
    have hbad : keyBad dir uk cdsk mdsk (trP.prefix i).erase := by
      rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      · rw [hkl.1 hd] at hc
        rcases hc with ⟨r, hr⟩ | hu
        · exact .inr (.inl ⟨hd, r, actionAt_later hej hr⟩)
        · exact .inl ((ukLabel uk).isCorrupt_mono _ _ hej hu)
      · rw [hkl.2 hd] at hc
        rcases hc with ⟨r, hr⟩ | hu
        · exact .inr (.inr ⟨hd, r, actionAt_later hej hr⟩)
        · exact .inl ((ukLabel uk).isCorrupt_mono _ _ hej hu)
    exact keyBad_false hnoak huk hU.2.1 hU.2.2 hbad
  rcases hkey2 with hkp | ⟨l2, hu2, hlm2⟩
  · exact (hnp hkp).elim
  -- the direction and the link
  rw [Bytes.usage.mono _ _ _ (Trace.prefix.mono_index trP j i (by omega))
    (Bytes.wellFormed_of_invariant _ _ hk2I), hku] at hu2
  obtain ⟨rfl, rfl⟩ := skUsage_inj hu2
  have hej := prefix_erase_le trP j
  obtain ⟨a1, u1, o1, o1', p1, p2, ho1⟩ := hlm
  obtain ⟨a3, u3, o3, o3', r1, r2, ho3⟩ := hlm2
  obtain rfl := link_eq hres (pairing_later he p1) (pairing_later he p2) ho1
  obtain rfl := link_eq hres (pairing_later hej r1) (pairing_later hej r2) ho3
  -- the mode
  have hshA : shapeOk mode c m := by
    rw [Trace.erase_prefix] at hjs
    obtain ⟨-, -, -, c3, u3', m3, k3, har3, -, hsh3, -⟩ := act_inv hinv (actionAt_prefix hjs).2
    have ht := tuple_inj sig_known rfl (by simp) har3
    simp only [List.cons.injEq, and_true] at ht
    obtain ⟨rfl, -, hmac3⟩ := ht
    obtain ⟨rfl, -⟩ := hmac_inj hmac3
    exact hsh3
  exact ⟨shape_unique hshA hsh2, rfl, rfl⟩

end DNP3
