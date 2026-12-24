/-
  Design document §16 (D70): the lemmas `update_key_sourced` and `sessionkeys_sourced` of
  `examples/jcs18/dnp3-amoah-attack.spthy` (and its copy in `ESORICS-symmetric-only`), proven with
  Bob DyLean's methodology, without hypotheses: the invariants and proofs of `dnp3.spthy`'s
  (`Distribution/examples/jcs18/ESORICS_symmetric_only/dnp3/Dnp3SymmDYProofs.lean` before its ASDU lemmas), with the model's variable names. The
  model's aggressive-mode MACs lack the `'amode'` tag (Amoah's attack); these lemmas do not depend
  on it.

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

  (`Dnp3AmoahProofs` proves `countervalue_uniqueness` of the same theory.)
-/
import Distribution.examples.jcs18.Shared.Dnp3Amoah
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace DNP3_incorrect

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

/-- An update key `UK` of the link `l` of the pairing `(a, u, o)`, for the predicates. -/
def ukKey [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (UK l a u o : Bytes) (tr : ProofTrace) : Prop :=
  UK.WellFormed tr ∧ UK.label tr = ukLabel UK ∧ UK.HasUsage (ukUsage UK l a u o) tr ∧
    pairing l a u o tr.erase ∧ logged tr.erase (Action.NewUpdateKey l UK)

instance preds : AppPreds where
  encPred u m tr :=
    (∀ A, u = akUsage A → ∀ usr uk cd, m = ⟪usr, uk, cd⟫ → isPub usr = true ∧ ∃ l o, ukKey uk l A usr o tr) ∧
    (∀ K l a us o, u = ukUsage K l a us o → ∀ c k s, m = ⟪c, k, s⟫ →
      c.WellFormed tr ∧ c.label tr = cdLabel c K ∧ k.WellFormed tr ∧ k.label tr = mdLabel k K ∧
        c.HasUsage Usage.nothing tr ∧ k.HasUsage Usage.nothing tr ∧ ∃ k', logged tr.erase (Action.NewSKs l K c k'))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := ∀ K l a u o, k.usage tr = ukUsage K l a u o → ∀ x y z w, m = ⟪x, y, z, w⟫ → x = o ∨ x = u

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
    intro _ _ _ k m tr1 tr2 hwk _ hle h K l a u o hu
    rw [← Bytes.usage.mono k tr1 tr2 hle hwk] at hu
    exact h K l a u o hu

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

/-- A key that a MAC may use without the update keys' MAC predicate: publishable, or not of an update
    key's usage. -/
def skOk (c : Bytes) (tr : ProofTrace) : Prop :=
  c.Publishable tr ∨ ∀ K l a u o, c.usage tr ≠ ukUsage K l a u o

theorem skOk_later {c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hc : c.Invariant tr1) (h : skOk c tr1) :
    skOk c tr2 := by
  rcases h with h | h
  · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle h)
  · right; intro K l a u o hu
    rw [← Bytes.usage.mono c tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hc)] at hu
    exact h K l a u o hu

theorem skOk_of_nothing {c : Bytes} {tr : ProofTrace} (hc : c.Invariant tr) (hu : c.HasUsage Usage.nothing tr) :
    skOk c tr := by
  rcases hu with hu | hu
  · right; intro K l a u o h; rw [hu] at h; simp [ukUsage, Usage.nothing] at h
  · exact .inl ⟨hc, hu⟩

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
    | .F_OutInvariants oid ak u o l => akI ak tr ∧ pairing l ak u o tr.erase ∧ l = linkO oid
    | .F_OutWaitForReply _ ksq _ _ c m ch => ksq.Publishable tr ∧ c.Publishable tr ∧ m.Publishable tr ∧
        ch.Publishable tr
    | .F_OutCCSInvariant _ _ ac => ac.Publishable tr
    | .L_UserState _ _ _ c m st => c.Publishable tr ∧ m.Publishable tr ∧
        ∀ x, st = ⟪pub "WaitForReply", x⟫ → x.Publishable tr
    | .F_UserInvariants uid ak u o l => akI ak tr ∧ pairing l ak u o tr.erase ∧ l = linkU uid
    | .F_UserWaitForReply _ _ _ c m ch => c.Publishable tr ∧ m.Publishable tr ∧ ch.Publishable tr
    | .F_UserMCSInvariant _ _ ac => ac.Publishable tr
    | .UserUpdateKey uid _ k => ∃ a u o, ukI k (linkU uid) a u o tr
    | .F_UserSessKeys _ _ st c m => st.Publishable tr ∧ c.Invariant tr ∧ m.Invariant tr ∧ skOk c tr ∧ skOk m tr
    | .L_OutSentKeyStatus _ x => x.Publishable tr
    | .OutUpdateKey oid _ k => outK oid k tr
    | .F_OutSessKeys _ _ st c m => st.Publishable tr ∧ c.Invariant tr ∧ m.Invariant tr ∧ skOk c tr ∧ skOk m tr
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
    | F_OutInvariants _ ak _ _ _ => exact ⟨akI_later hle h.1, pairing_later he h.2.1, h.2.2⟩
    | F_OutWaitForReply _ ksq _ _ c m ch => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2.1, P _ h.2.2.2⟩
    | F_OutCCSInvariant _ _ ac => exact P _ h
    | L_UserState _ _ _ c m st => exact ⟨P _ h.1, P _ h.2.1, fun x hx => P _ (h.2.2 x hx)⟩
    | F_UserInvariants _ ak _ _ _ => exact ⟨akI_later hle h.1, pairing_later he h.2.1, h.2.2⟩
    | F_UserWaitForReply _ _ _ c m ch => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2⟩
    | F_UserMCSInvariant _ _ ac => exact P _ h
    | UserUpdateKey _ _ k => obtain ⟨a, u, o, h⟩ := h; exact ⟨a, u, o, ukI_later hle h⟩
    | F_UserSessKeys _ _ st c m =>
      exact ⟨P _ h.1, I _ h.2.1, I _ h.2.2.1, skOk_later hle h.2.1 h.2.2.2.1, skOk_later hle h.2.2.1 h.2.2.2.2⟩
    | L_OutSentKeyStatus _ x => exact P _ h
    | OutUpdateKey _ _ k => exact outK_later hle h
    | F_OutSessKeys _ _ st c m =>
      exact ⟨P _ h.1, I _ h.2.1, I _ h.2.2.1, skOk_later hle h.2.1 h.2.2.2.1, skOk_later hle h.2.2.1 h.2.2.2.2⟩
    | OutUpdateKeyChallenge _ cd => exact P _ h
    | F_WaitForKCC _ _ _ c m k =>
      exact ⟨P _ h.1, P _ h.2.1, fun x K hk => let ⟨a, u, o, h'⟩ := h.2.2 x K hk; ⟨a, u, o, ukI_later hle h'⟩⟩
    | UserCCSInvariant _ _ ci ac => exact ⟨P _ h.1, P _ h.2⟩
    | OutMCSInvariant _ _ ci ac => exact ⟨P _ h.1, P _ h.2⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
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

/-- A MAC under a key that is publishable, or not of an update key's usage. -/
theorem hmac_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Invariant tr) (hk : k.Invariant tr) (hs : skOk k tr) :
    hmac(m, k).Publishable tr := by
  refine hmac_pub' hm hk ?_
  rcases hs with hp | hn
  · exact .inr hp
  · exact .inl fun K l a u o hu => (hn K l a u o hu).elim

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

theorem a3c_ok : RuleInvF A3_C_AR_Authentication_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Reply
  obtain ⟨⟨h1, h2, -⟩, -, ⟨-, h3, h4, hs3, hs4⟩, h5⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h5 (by simp) σ.CSQ (by simp)
  refine ⟨by simp [eventInv_mkInstance, A3_C_AR_Authentication_Reply, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A3_C_AR_Authentication_Reply
  refine ⟨⟨⟨?_, ?_, wfr_pub⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> autoP⟩

theorem a3cAgg_ok : RuleInvF A3_C_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Aggressive
  obtain ⟨⟨h1, h2, -⟩, -, -, ⟨-, h3, h4, hs3, hs4⟩⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h1 (by simp) σ.cCSQ (by simp)
  have hi := tuple_args_publishable sig_known rfl h1 (by simp) σ.cinv (by simp)
  have hc := tuple_args_publishable sig_known rfl h1 (by simp) σ.cChal (by simp)
  refine ⟨by simp [eventInv_mkInstance, A3_C_AR_Authentication_Aggressive, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A3_C_AR_Authentication_Aggressive
  refine ⟨⟨?_, ?_, wfr_pub⟩, ?_⟩ <;> autoP⟩

theorem a4c_ok : RuleInvF A4_receive_C_AC_of_ASDU (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_receive_C_AC_of_ASDU
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, h4⟩, -, -, -⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A4_receive_C_AC_of_ASDU, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A4_receive_C_AC_of_ASDU
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a4cIdle_ok : RuleInvF A4_idle_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_idle_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, h4, -, -, h5, -⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  refine ⟨by simp [eventInv_mkInstance, A4_idle_receive_C_AC_aggressive, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A4_idle_receive_C_AC_aggressive
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

theorem a4cWait_ok : RuleInvF A4_waiting_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, -⟩, -, -, h5, -⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  have ha := tuple_args_publishable sig_known rfl h2 (by simp) ⟪h(σ.CSQ), σ.USR, σ.CD⟫ (by simp)
  refine ⟨by simp [eventInv_mkInstance, A4_waiting_receive_C_AC_aggressive, ActInv.inv], fun tr' hle _ hlog => ?_⟩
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
  obtain ⟨⟨h1, h2, h3, -⟩, -, ⟨-, h4, h5, hs4, hs5⟩, h6⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h6 (by simp) σ.CSQ (by simp)
  refine ⟨by simp [eventInv_mkInstance, A3_M_AR_Authentication_Reply, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A3_M_AR_Authentication_Reply
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> autoP⟩

theorem a3mAgg_ok : RuleInvF A3_M_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_M_AR_Authentication_Aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, -, -, ⟨-, h4, h5, hs4, hs5⟩⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.mCSQ (by simp)
  have hi := tuple_args_publishable sig_known rfl h3 (by simp) σ.cinv (by simp)
  have hc := tuple_args_publishable sig_known rfl h3 (by simp) σ.mChal (by simp)
  refine ⟨by simp [eventInv_mkInstance, A3_M_AR_Authentication_Aggressive, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A3_M_AR_Authentication_Aggressive
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> autoP⟩

theorem a4m_ok : RuleInvF A4_receive_M_AC_of_ASDU (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_receive_M_AC_of_ASDU
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, h3⟩, -, -, -⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A4_receive_M_AC_of_ASDU, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A4_receive_M_AC_of_ASDU
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem a4mIdle_ok : RuleInvF A4_idle_receive_M_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_idle_receive_M_AC_aggressive
  obtain ⟨⟨h1, h2, -⟩, h3, -, -, h4, -⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.mChal (by simp)
  refine ⟨by simp [eventInv_mkInstance, A4_idle_receive_M_AC_aggressive, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A4_idle_receive_M_AC_aggressive
  refine ⟨?_, ?_, wfr_pub⟩ <;> autoP⟩

theorem a4mWait_ok : RuleInvF A4_waiting_receive_M_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_M_AC_aggressive
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, -⟩, -, -, h4, -⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.mCSQ (by simp)
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.mChal (by simp)
  refine ⟨by simp [eventInv_mkInstance, A4_waiting_receive_M_AC_aggressive, ActInv.inv], fun tr' hle _ hlog => ?_⟩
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
    (hcu : c.HasUsage Usage.nothing tr) (hm : m.Invariant tr) (hml : m.label tr = mdLabel m K)
    (hmu : m.HasUsage Usage.nothing tr) (hs : s.Publishable tr) (hk : ukI K l a u o tr)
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
    c.Invariant tr ∧ m.Invariant tr ∧ skOk c tr ∧ skOk m tr ∧
      ((c.label tr = cdLabel c K ∧ m.label tr = mdLabel m K) ∨ (ukLabel K).IsCorrupt tr.erase) ∧
      ((ukLabel K).IsCorrupt tr.erase ∨ ∃ l a u o o' m', logged tr.erase (Action.NewSKs l K c m') ∧
        pairing l a u o tr.erase ∧ pairing (linkO oid) a u o' tr.erase ∧ (o' = o ∨ o' = u)) := by
  rw [esenc] at hp
  obtain ⟨hmI, hok⟩ := senc_inv hp
  have hcI := tuple_args_Invariant sig_known rfl hmI c (by simp)
  have hmI' := tuple_args_Invariant sig_known rfl hmI m (by simp)
  obtain ⟨hKI, hKu, hKs⟩ := hk
  -- a publishable key is corrupt
  have hKpc : K.Publishable tr → (ukLabel K).IsCorrupt tr.erase := by
    intro hKp
    rcases hKs with hc | ⟨l, a, u, o, o', hU, -, -⟩
    · exact hc
    · exact uk_corrupt hU.2.1 hKp.2
  -- the plaintext is publishable when the key is
  have hplain : K.Publishable tr → ⟪c, m, s⟫.Publishable tr := by
    intro hKp
    rcases hok with ⟨hflow, -⟩ | ⟨hmp, -⟩
    · exact ⟨hmI, Label.canFlow_trans _ _ _ _ hflow hKp.2⟩
    · exact hmp
  have hfromPub : K.Publishable tr → c.Invariant tr ∧ m.Invariant tr ∧ skOk c tr ∧ skOk m tr ∧
      ((c.label tr = cdLabel c K ∧ m.label tr = mdLabel m K) ∨ (ukLabel K).IsCorrupt tr.erase) ∧
      ((ukLabel K).IsCorrupt tr.erase ∨ ∃ l a u o o' m', logged tr.erase (Action.NewSKs l K c m') ∧
        pairing l a u o tr.erase ∧ pairing (linkO oid) a u o' tr.erase ∧ (o' = o ∨ o' = u)) := by
    intro hKp
    have hpl := hplain hKp
    exact ⟨hcI, hmI', .inl (tuple_args_publishable sig_known rfl hpl (by simp) c (by simp)),
      .inl (tuple_args_publishable sig_known rfl hpl (by simp) m (by simp)), .inr (hKpc hKp), .inl (hKpc hKp)⟩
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
  refine ⟨hcI, hmI', skOk_of_nothing hcI hcu, skOk_of_nothing hmI' hmu, .inl ⟨hcl, hml⟩, ?_⟩
  rcases hKs with hc | ⟨l', a', u', o', o'', hU, hpo, ho⟩
  · exact .inl hc
  · rcases hU.2.2.1 with hu' | hu'
    · rw [hu] at hu'
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := ukUsage_inj hu'
      exact .inr ⟨l, a, u, o, o'', m', hn, hU.2.2.2.1, hpo, ho⟩
    · exact .inl (uk_corrupt hU.2.1 hu')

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
  if i = 0 then (fun v => cdLabel v σ.UK, Usage.nothing)
  else if i = 1 then (fun v => mdLabel v σ.UK, Usage.nothing) else noL

theorem s3_ok : RuleInvF S3_SKC_session_key_change s3L := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S3_SKC_session_key_change
  obtain ⟨⟨h1, h2, -⟩, ⟨-, -, hlk⟩, ⟨a, u, o, hk⟩, h3⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.KSQ (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro x hx
    simp only [S3_SKC_session_key_change, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals try trivial
    show srcOk σ.linkid σ.UK tr
    rw [hlk]
    exact .inr ⟨_, a, u, o, o, hk.2.2.2.2, hk.2.2.2.1, hk.2.2.2.1, .inl rfl⟩
  goalR S3_SKC_session_key_change
  have f0 := lift3 hle (hfr 0 (by decide))
  have f1 := lift3 hle (hfr 1 (by decide))
  have f2 : fr[2].Publishable tr' := fresh_pub (lift3 hle (hfr 2 (by decide)))
  have hl0 : fr[0].label tr' = cdLabel fr[0] σ.UK := f0.2.1
  have hl1 : fr[1].label tr' = mdLabel fr[1] σ.UK := f1.2.1
  have hu0 : fr[0].HasUsage Usage.nothing tr' := f0.2.2
  have hu1 : fr[1].HasUsage Usage.nothing tr' := f1.2.2
  have hk' := ukI_later hle hk
  have hn : ∃ k', logged tr'.erase (Action.NewSKs (linkU σ.uid) σ.UK fr[0] k') :=
    ⟨fr[1], tr.length, by
      rw [← hlk]
      exact actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> first | rfl | exact ⟨rfl, rfl⟩)⟩
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, ⟨?_, f0.1, f1.1, skOk_of_nothing f0.1 hu0, skOk_of_nothing f1.1 hu1⟩,
    ⟨_, f0.1, hl0⟩, ⟨_, f1.1, hl1⟩⟩, ?_⟩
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
  obtain ⟨hcI, hmI, hsc, hsm, hlab, hsrc⟩ := sk_received hsenc hok
  have hSI := inv_of_pub hIn
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S4_SKS_session_key_status, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · show srcOk σ.linkid σ.UK tr
      rw [hlk]
      rcases hok.2.2 with hc | ⟨l, a, u, o, o', hU, hpo, ho⟩
      · exact .inl hc
      · exact .inr ⟨l, a, u, o, o', hU.2.2.2.2, hU.2.2.2.1, hpo, ho⟩
    · refine ⟨hlab.imp (fun ⟨h1, h2⟩ => ⟨hcI, h1, hmI, h2⟩) id, ?_⟩
      rw [hlk]
      exact hsrc
  goalR S4_SKS_session_key_status
  have hsc' := skOk_later hle hcI hsc
  have hsm' := skOk_later hle hmI hsm
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, hsc', hsm'⟩⟩, ?_⟩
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
    · refine .inl fun K l a u o hu x y z w hm => ?_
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
    exact ⟨g0.1, g0.2.1⟩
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
    ⟨?_, ?_, ?_, .inl ?_, .inl ?_⟩, ⟨?_, ?_, ?_, .inl ?_, .inl ?_⟩, ?_, ?_, ?_, ⟨_, _, _, hU⟩⟩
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
  have hsrc : (ukLabel σ.UK).IsCorrupt tr.erase ∨
      ∃ l o, ukI σ.UK l σ.AK σ.USR o tr ∧ (σ.OSID = o ∨ σ.OSID = σ.USR) := by
    rcases hUs with hc | ⟨l, o, hU⟩
    · exact .inl hc
    rcases hmac_inv hmacu with hm | hkp
    · rcases hU.2.2.1 with hus | hus
      · exact .inr ⟨l, o, hU, hm _ _ _ _ _ hus _ _ _ _ rfl⟩
      · exact .inl (uk_corrupt hU.2.1 hus)
    · exact .inl (uk_corrupt hU.2.1 hkp.2)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha'
    simp only [U6_UKCC_Update_Key_Change_Confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · trivial
    · show srcOk σ.linkid σ.UK tr
      rcases hsrc with hc | ⟨l, o, hU, ho⟩
      · exact .inl hc
      · exact .inr ⟨l, σ.AK, σ.USR, o, σ.OSID, hU.2.2.2.2, hU.2.2.2.1, hpa, ho⟩
  goalR U6_UKCC_Update_Key_Change_Confirmation
  have he := Trace.erase.mono _ _ hle
  have hout : outK σ.oid σ.UK tr' := by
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
    · refine .inl fun K l' a u o' hu' x y z w hm => ?_
      rw [← Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hUI), hu] at hu'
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
    · show srcOk σ.linkid σ.UK tr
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

end DNP3_incorrect
