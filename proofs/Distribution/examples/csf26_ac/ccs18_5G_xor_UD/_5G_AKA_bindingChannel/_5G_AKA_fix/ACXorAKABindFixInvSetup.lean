import TamarinDyLean.ProtocolProofs.ACProofSetup
/-
  Design document §16: the invariant for `anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev`
  of `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy` (5G AKA with binding channels and the
  fix that puts `SNID` into the MAC, CCS'18), with Bob DyLean's methodology. The rule obligations are in
  `AKABindFixRules1.lean` and `AKABindFixRules2.lean`, the lemma in `AKABindFixInv.lean`.

  The lemma needs one secret: the subscriber key `k` (corrupt once revealed, `Rev(_, <'k', k>)`). Every
  other fresh value is public, and so are all key derivations but `f1`: `f1(k, <SQN, RAND, SNID>)` is
  corrupt once the SEAF of `SNID = <'5G', idSN>` logged `Running_anonymous(idSN, <'UE','SEAF',<'K_seaf',
  K_seaf>>)` for the `K_seaf` of the same `k`, `RAND`, `idSN` and `SQN` (it then publishes the MAC in
  `AUTN`), or once `idSN`'s channels are compromised. So a UE that checked the MAC knows the SEAF's
  `Running_anonymous`, or a compromise.

  A message in a secure channel to `B` is publishable once `B`'s channels are compromised; it is
  publishable, or an honest HSS's `aia` message to the SEAF `B` with the shape that the MAC's release
  needs. The commits record the UE's `Sqn_UE_Use` and its key's subscription, for injectivity.

  Everything is in the namespace `«5G_aka_fix».BF`, so that the lemma's module can also import the
  bookkeeping lemmas of `AKABindFixSourcesProofs.lean` (for `sqn_ue_unique`).
-/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA_fix.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACXorNormal

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix».BF

#tamarin_proof_traces roles [("f1", Tamarin.Role.kdf), ("f2", Tamarin.Role.kdf), ("f3", Tamarin.Role.kdf),
  ("f4", Tamarin.Role.kdf), ("f5", Tamarin.Role.kdf), ("f1_star", Tamarin.Role.kdf),
  ("f5_star", Tamarin.Role.kdf), ("KDF", Tamarin.Role.kdf), ("SHA256", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Terms -/

/-- `SNID = <'5G', idSN>`. -/
abbrev snid (sn : Bytes) : Bytes := ⟪pub "5G", sn⟫
/-- `K_seaf = KDF(KDF(<CK, IK>, <SNID, SQN ⊕ AK>), SNID)` for the key `k`, `RAND = r` and `SQN = s`. -/
abbrev kseafF (k r sn s : Bytes) : Bytes := KDF(KDF(⟪f3(k, r), f4(k, r)⟫, ⟪snid sn, xorr(f5(k, r), s)⟫), snid sn)

/-! ## Trace predicates -/

/-- `t` was revealed by someone: `Rev(X, t)` was logged. -/
def revOf (tr : ExecTrace) (t : Bytes) : Prop := ∃ j X, ActionAt tr j (LAction.user (Action.Rev X t))

/-- `X`'s secure channels were compromised. -/
def scRev (tr : ExecTrace) (X : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Rev X (pub "secureChannel")))

/-- The subscription of `supi` to `idHN` with the key `k`: the fresh values of one `add_subscription`
    step, which logged `Subscribe(supi, idHN)`. -/
def subRel (supi idHN k sqn : Bytes) (tr : ExecTrace) : Prop :=
  ∃ p, supi = freshAt p ∧ k = freshAt (p + 1) ∧ sqn = freshAt (p + 2) ∧
    ActionAt tr (p + 3) (LAction.user (Action.Subscribe supi idHN))

/-- The SEAF `sn` released the MAC of `k`, `r`, `sn`, `s`: it logged `Running_anonymous` for its `K_seaf`. -/
def relAt (tr : ExecTrace) (k r sn s : Bytes) : Prop :=
  ∃ j, ActionAt tr j
    (LAction.user (Action.Running_anonymous sn ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", kseafF k r sn s⟫⟫))

theorem revOf_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {t : Bytes} (h : revOf tr1 t) : revOf tr2 t :=
  let ⟨j, X, h⟩ := h; ⟨j, X, actionAt_later hle h⟩

theorem scRev_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {X : Bytes} (h : scRev tr1 X) : scRev tr2 X :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

theorem subRel_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {s h k q : Bytes} (h1 : subRel s h k q tr1) :
    subRel s h k q tr2 :=
  let ⟨p, e1, e2, e3, h1⟩ := h1; ⟨p, e1, e2, e3, actionAt_later hle h1⟩

theorem relAt_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {k r sn s : Bytes} (h : relAt tr1 k r sn s) :
    relAt tr2 k r sn s :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

/-! ## Labels -/

/-- The label of a subscriber key `k`: corrupt once revealed. -/
def kLab (k : Bytes) : Label where
  IsCorrupt tr := revOf tr ⟪pub "k", k⟫
  isCorrupt_mono _ _ hle := revOf_later hle

/-- The protocol's part of the label of `f1(args)`: for `args = [k, <s, r, SNID>]`, corrupt once the SEAF
    released it, or once the serving network's channels are compromised. -/
def f1L (args : List Bytes) : Label where
  IsCorrupt tr := ∃ k s r sn, args = [k, ⟪s, r, snid sn⟫] ∧ (relAt tr k r sn s ∨ scRev tr sn)
  isCorrupt_mono _ _ hle := fun ⟨k, s, r, sn, e, h⟩ => ⟨k, s, r, sn, e, h.imp (relAt_later hle) (scRev_later hle)⟩

/-- The protocol's part of the labels of key derivations: `f1`'s, the others public. -/
def kdfLab (h : String) (args : List Bytes) : Label := if h = "f1" then f1L args else Label.pub

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred _ _ _ := False
  kdfLabel h args := kdfLab h args

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by intro _ _ _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts -/

/-- A subscriber key: fresh, with its label. -/
def kOk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = kLab k ∧ k.HasUsage Usage.nothing tr ∧ isFresh k = true

/-- A subscription and its values. -/
def ltkOk (supi idHN k sqn : Bytes) (tr : ProofTrace) : Prop :=
  subRel supi idHN k sqn tr.erase ∧ kOk k tr ∧ supi.Publishable tr ∧ sqn.Publishable tr ∧ idHN.Publishable tr

/-- An honest HSS's `aia` message to the SEAF `B`: `<RAND, HXRES_star, K_seaf, <SQN ⊕ AK, MAC>>` with
    `MAC = f1(k, <SQN, RAND, SNID>)` and `K_seaf` of the same values, for `B`'s `SNID`. -/
def aiaHonest (B m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ R HX K k s, m = ⟪pub "aia", ⟪R, HX, K, ⟪xorr(f5(k, R), s), f1(k, ⟪s, R, snid B⟫)⟫⟫⟫ ∧ K = kseafF k R B s ∧
    R.Publishable tr ∧ HX.Publishable tr ∧ K.Publishable tr ∧ k.Invariant tr ∧ s.Publishable tr ∧
    B.Publishable tr

/-- A message `m` in the secure channel `cid` to `B`. -/
def chanOk (cid B m : Bytes) (tr : ProofTrace) : Prop :=
  cid.Publishable tr ∧ m.Invariant tr ∧ (∀ tr', tr ≤ tr' → scRev tr'.erase B → m.Publishable tr') ∧
    (m.Publishable tr ∨ aiaHonest B m tr)

/-! ### On later traces -/

section Later

variable {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
include hle

theorem pub_later {x : Bytes} (h : x.Publishable tr1) : x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h
theorem inv_later' {x : Bytes} (h : x.Invariant tr1) : x.Invariant tr2 := Bytes.Invariant.mono_fast _ _ _ hle h
theorem erase_later : tr1.erase ≤ tr2.erase := Trace.erase.mono tr1 tr2 hle

theorem kOk_later {k : Bytes} (h : kOk k tr1) : kOk k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩; ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

theorem ltkOk_later {s h k q : Bytes} (h1 : ltkOk s h k q tr1) : ltkOk s h k q tr2 :=
  ⟨subRel_later (erase_later hle) h1.1, kOk_later hle h1.2.1, pub_later hle h1.2.2.1, pub_later hle h1.2.2.2.1,
    pub_later hle h1.2.2.2.2⟩

theorem aiaHonest_later {B m : Bytes} (h : aiaHonest B m tr1) : aiaHonest B m tr2 := by
  obtain ⟨R, HX, K, k, s, e, eK, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨R, HX, K, k, s, e, eK, pub_later hle h1, pub_later hle h2, pub_later hle h3, inv_later' hle h4,
    pub_later hle h5, pub_later hle h6⟩

theorem chanOk_later {cid B m : Bytes} (h : chanOk cid B m tr1) : chanOk cid B m tr2 :=
  ⟨pub_later hle h.1, inv_later' hle h.2.1, fun tr' h2 hs => h.2.2.1 tr' (Trace.le_trans _ _ _ hle h2) hs,
    h.2.2.2.imp (pub_later hle) (aiaHonest_later hle)⟩

end Later

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS cid _ B m => chanOk cid B m tr
    | .Sec cid _ B m => chanOk cid B m tr
    | .RcvS cid _ B m => chanOk cid B m tr
    | .SEAF _ SNID => SNID.Publishable tr
    | .HSS idHN sk => idHN.Publishable tr ∧ sk.Publishable tr
    | .Pk _ p => p.Publishable tr
    | .Ltk_Sym supi idHN k sqn => ltkOk supi idHN k sqn tr
    | .Sqn_UE _ _ Sqn _ count => Sqn.Publishable tr ∧ count.Publishable tr
    | .Sqn_HSS _ _ Sqn _ count => Sqn.Publishable tr ∧ count.Publishable tr
    | .St_1_UE _ supi idHN k sqn => ltkOk supi idHN k sqn tr
    | .St_1_SEAF _ _ SNID cs idHN cid =>
        SNID.Publishable tr ∧ cs.Publishable tr ∧ idHN.Publishable tr ∧ cid.Publishable tr
    | .St_1_HSS _ _ supi _ _ _ _ _ _ _ _ _ cid => supi.Publishable tr ∧ cid.Publishable tr
    | .St_2_SEAF _ _ SNID cs idHN RAND _ K cid =>
        SNID.Publishable tr ∧ cs.Publishable tr ∧ idHN.Publishable tr ∧ RAND.Publishable tr ∧
          K.Publishable tr ∧ cid.Publishable tr
    | .St_2_UE _ _ _ _ _ _ K => K.Publishable tr
    | .St_3_SEAF _ _ _ _ _ _ _ K _ => K.Publishable tr
    | .St_4_SEAF _ _ _ _ _ _ _ _ _ _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | SndS => exact chanOk_later hle h
    | Sec => exact chanOk_later hle h
    | RcvS => exact chanOk_later hle h
    | SEAF => exact pub_later hle h
    | HSS => exact ⟨pub_later hle h.1, pub_later hle h.2⟩
    | Pk => exact pub_later hle h
    | Ltk_Sym => exact ltkOk_later hle h
    | Sqn_UE => exact ⟨pub_later hle h.1, pub_later hle h.2⟩
    | Sqn_HSS => exact ⟨pub_later hle h.1, pub_later hle h.2⟩
    | St_1_UE => exact ltkOk_later hle h
    | St_1_SEAF =>
      exact ⟨pub_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
    | St_1_HSS => exact ⟨pub_later hle h.1, pub_later hle h.2⟩
    | St_2_SEAF =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨pub_later hle h1, pub_later hle h2, pub_later hle h3, pub_later hle h4, pub_later hle h5,
        pub_later hle h6⟩
    | St_2_UE => exact pub_later hle h
    | St_3_SEAF => exact pub_later hle h
    | St_4_SEAF => trivial

/-! ## Invariants of actions -/

/-- `X` is an honest party of the event. -/
def honestIn (X : Bytes) (acts : List (LAction Action)) : Prop := LAction.user (Action.Honest X) ∈ acts

/-- A reveal of a subscriber key also logs the reveal by its SUPI. -/
def revOk (t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∀ k, t = ⟪pub "k", k⟫ → ∃ supi idHN sqn, subRel supi idHN k sqn tr ∧
    LAction.user (Action.Rev supi ⟪pub "k", k⟫) ∈ acts

/-- A reveal of some subscriber key by an honest party of the event. -/
def kRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∃ X key j, ActionAt tr j (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧ honestIn X acts

/-- A compromise of the channels of an honest party of the event. -/
def scRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop := ∃ X, scRev tr X ∧ honestIn X acts

/-- What the lemma asks of a UE's `Commit(a, b, <'UE','SEAF',<'K_seaf', x>>)`: the SEAF's
    `Running_anonymous`, or a reveal or compromise of an honest party; and for injectivity, the event's
    `Sqn_UE_Use(supi, idHN, S)` with `x` the `K_seaf` of `supi`'s key and the sequence number `S` (a
    multiset union). -/
def commitOk (b t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∀ x, t = ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", x⟫⟫ →
    ((∃ j, ActionAt tr j (LAction.user (Action.Running_anonymous b t))) ∨ kRevH acts tr ∨ scRevH acts tr) ∧
    ∃ supi idHN sqn k R S, subRel supi idHN k sqn tr ∧ LAction.user (Action.Sqn_UE_Use supi idHN S) ∈ acts ∧
      x = kseafF k R b S ∧ ∃ L, S = node "union" L

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev _ t => revOk t acts tr.erase
    | .Subscribe s h => (∃ p, s = freshAt p ∧ tr.length = p + 3) ∧
        ∃ sqn k, acts = [LAction.user (Action.Subscribe s h), LAction.user (Action.Sqn_Create s h sqn),
          LAction.user (Action.CreateUser s k h)]
    | .Commit _ b t => commitOk b t acts tr.erase
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-! ## The labels of fresh values (`RuleInvF`) -/

/-- Every fresh value public. -/
def pubL {V : Type} : V → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)
/-- `add_subscription`: `k` (fresh value 1) with its label, `supi` and `sqn_root` public. -/
def subL {V : Type} : V → Nat → (Bytes → Label) × Usage :=
  fun _ i => (fun v => if i = 1 then kLab v else Label.pub, Usage.nothing)

/-! ## Helpers -/

theorem hf1 (a b : Bytes) : f1(a, b) = node "f1" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf2 (a b : Bytes) : f2(a, b) = node "f2" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf3 (a b : Bytes) : f3(a, b) = node "f3" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf4 (a b : Bytes) : f4(a, b) = node "f4" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf5 (a b : Bytes) : f5(a, b) = node "f5" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf1s (a b : Bytes) : f1_star(a, b) = node "f1_star" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf5s (a b : Bytes) : f5_star(a, b) = node "f5_star" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hKDF (a b : Bytes) : KDF(a, b) = node "KDF" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_nodeAC sig_knownAC rfl a b
theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := by
  rw [← mkAC_xorr]; exact (app_acSym sig_knownAC (s := xorrSym) (by decide) [a, b]).2

theorem xorArgsU_publishable {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) : ∀ a ∈ xorArgsU b, a.Publishable tr := by
  rw [← acArgs_xorr]; exact acArgs_publishable (s := xorrSym) (by decide) (by decide) (by decide) h
theorem hpk (x : Bytes) : pk(x) = node "pk" [x] :=
  app_reservedAC sig_knownAC (by simp [Semantics.Signature.dhSyms, sig_multiset, sig_dh, sig_xor]) (by decide) (by decide)

theorem role_f1 : AppRoles.role "f1" = some .kdf := rfl

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A value whose label is corrupt now is publishable. -/
theorem pub_of_corrupt {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hc : (x.label tr).IsCorrupt tr.erase) :
    x.Publishable tr :=
  ⟨hi, fun _ hle _ => (x.label tr).isCorrupt_mono _ _ hle hc⟩

/-- A function symbol applied to two publishable values. -/
theorem app2_pub {f : String} {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by
      first | exact Or.inl (by decide) | exact Or.inr rfl | decide) :
    (Tamarin.app sig f [a, b]).Publishable tr :=
  app_publishableAC sig_knownAC f [a, b] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption) hpriv

theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (⟪a, b⟫ : Bytes).Publishable tr :=
  tuple_pub (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem triple_pub {a b c : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) : (⟪a, b, c⟫ : Bytes).Publishable tr :=
  tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption)

theorem quad_pub {a b c d : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) (hd : d.Publishable tr) : (⟪a, b, c, d⟫ : Bytes).Publishable tr :=
  tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl) <;> assumption)

theorem pair_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (⟪a, b⟫ : Bytes).Invariant tr :=
  tuple_InvariantAC sig_knownAC rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem triple_inv {a b c : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hc : c.Invariant tr) : (⟪a, b, c⟫ : Bytes).Invariant tr :=
  tuple_InvariantAC sig_knownAC rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption)

theorem quad_inv {a b c d : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hc : c.Invariant tr) (hd : d.Invariant tr) : (⟪a, b, c, d⟫ : Bytes).Invariant tr :=
  tuple_InvariantAC sig_knownAC rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl) <;> assumption)

/-- The components of a publishable pair. -/
theorem pair_args_pub {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫ : Bytes).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishableAC sig_knownAC rfl h (by simp) a (by simp),
    tuple_args_publishableAC sig_knownAC rfl h (by simp) b (by simp)⟩

theorem triple_args_pub {a b c : Bytes} {tr : ProofTrace} (h : (⟪a, b, c⟫ : Bytes).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr :=
  ⟨tuple_args_publishableAC sig_knownAC rfl h (by simp) a (by simp),
    tuple_args_publishableAC sig_knownAC rfl h (by simp) b (by simp),
    tuple_args_publishableAC sig_knownAC rfl h (by simp) c (by simp)⟩

theorem quad_args_pub {a b c d : Bytes} {tr : ProofTrace} (h : (⟪a, b, c, d⟫ : Bytes).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr ∧ d.Publishable tr :=
  ⟨tuple_args_publishableAC sig_knownAC rfl h (by simp) a (by simp),
    tuple_args_publishableAC sig_knownAC rfl h (by simp) b (by simp),
    tuple_args_publishableAC sig_knownAC rfl h (by simp) c (by simp),
    tuple_args_publishableAC sig_knownAC rfl h (by simp) d (by simp)⟩

theorem pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj_of_free pair_free (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

theorem triple_inj {a b c a' b' c' : Bytes} (h : (⟪a, b, c⟫ : Bytes) = ⟪a', b', c'⟫) :
    a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj_of_free pair_free (xs := [a, b, c]) (ys := [a', b', c']) (by simp) h
  simpa using this

/-- A public key derivation of the key `k` and a value with the invariant. -/
theorem kfun_pub {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4" ∨ c = "f5" ∨ c = "f1_star" ∨ c = "f5_star")
    {k x : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hx : x.Invariant tr) : (node c [k, x]).Publishable tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨(node_Invariant_kdf hrole hcr [k, x] tr).2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption), ?_⟩
  intro trL _ _
  rw [node_label_kdf hrole hcr]
  simp only [Label.isCorrupt_join]
  left
  change (kdfLab c [k, x]).IsCorrupt trL
  have : kdfLab c [k, x] = Label.pub := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kdfLab]
  rw [this]
  exact Label.isCorrupt_pub trL

/-- `f1` of values with the invariant has the invariant. -/
theorem f1_inv {k m : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hm : m.Invariant tr) :
    (f1(k, m)).Invariant tr := by
  rw [hf1]
  exact (node_Invariant_kdf role_f1 (by decide) [k, m] tr).2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)

/-- **A released MAC is publishable**: `f1(k, <s, r, SNID>)`, once the SEAF released it or the serving
    network's channels are compromised. -/
theorem mac_pub {k s r sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hs : s.Invariant tr)
    (hr : r.Invariant tr) (hsn : sn.Invariant tr) (hrel : relAt tr.erase k r sn s ∨ scRev tr.erase sn) :
    (f1(k, ⟪s, r, snid sn⟫)).Publishable tr := by
  refine ⟨f1_inv hk (triple_inv hs hr (pair_inv (pub_publishable "5G" tr).1 hsn)), ?_⟩
  intro trL hle _
  rw [hf1, node_label_kdf role_f1 (by decide)]
  simp only [Label.isCorrupt_join]
  left
  change (kdfLab "f1" _).IsCorrupt trL
  simp only [kdfLab, ite_true]
  exact ⟨k, s, r, sn, rfl, hrel.imp (relAt_later hle) (scRev_later hle)⟩

/-- **A known MAC was released**, or its key is corrupt. -/
theorem mac_corrupt {k m : Bytes} {tr : ProofTrace} {trL : ExecTrace} (h : ((f1(k, m)).label tr).IsCorrupt trL) :
    (∃ k' s r sn, [k, m] = [k', ⟪s, r, snid sn⟫] ∧ (relAt trL k' r sn s ∨ scRev trL sn)) ∨
      (k.label tr).IsCorrupt trL := by
  rw [hf1] at h
  rcases kdf_corrupt role_f1 (by decide) h with h1 | h1
  · left
    change (kdfLab "f1" _).IsCorrupt trL at h1
    simp only [kdfLab, ite_true] at h1
    exact h1
  · exact .inr (h1 k (by simp))

/-- `K_seaf` of values with the invariant is publishable (all key derivations but `f1` are public). -/
theorem kseafF_pub {k r sn s : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hr : r.Invariant tr)
    (hsn : sn.Publishable tr) (hs : s.Publishable tr) : (kseafF k r sn s).Publishable tr := by
  have hsnid : (snid sn).Publishable tr := pair_pub (pub_publishable "5G" tr) hsn
  have h3 : (f3(k, r)).Publishable tr := by rw [hf3]; exact kfun_pub (.inr (.inl rfl)) hk hr
  have h4 : (f4(k, r)).Publishable tr := by rw [hf4]; exact kfun_pub (.inr (.inr (.inl rfl))) hk hr
  have h5 : (f5(k, r)).Publishable tr := by rw [hf5]; exact kfun_pub (.inr (.inr (.inr (.inl rfl)))) hk hr
  exact app2_pub (app2_pub (pair_pub h3 h4) (pair_pub hsnid (app2_pub h5 hs))) hsnid

/-- A channel message that is publishable. -/
theorem chanOk_of_pub {cid B m : Bytes} {tr : ProofTrace} (hc : cid.Publishable tr) (hm : m.Publishable tr) :
    chanOk cid B m tr :=
  ⟨hc, hm.1, fun _ hle _ => pub_later hle hm, .inl hm⟩

/-- A channel message that is not an `aia` message is publishable. -/
theorem chan_pub {cid B m : Bytes} {tr : ProofTrace} (h : chanOk cid B m tr) (hne : ∀ x, m ≠ ⟪pub "aia", x⟫) :
    m.Publishable tr := by
  rcases h.2.2.2 with h | ⟨R, HX, K, k, s, e, -⟩
  · exact h
  · exact absurd e (hne _)

theorem pub_ne_tag {s t : String} (hst : s ≠ t) (x y : Bytes) : (⟪pub s, x⟫ : Bytes) ≠ ⟪pub t, y⟫ :=
  fun e => pub_ne hst (pair_inj e).1

theorem pubsc_ne (s : String) (x : Bytes) : pub "secureChannel" ≠ ⟪pub s, x⟫ := by
  rw [hpair]; intro h
  have := congrArg (fun x => (Literal.bytesToLiteral x : Option ByteArray)) h
  simp only [bytes_disjoint.lit_node] at this
  simp [Tamarin.pub, Literal.bytesToLiteral_literalToBytes] at this

end «5G_aka_fix».BF
