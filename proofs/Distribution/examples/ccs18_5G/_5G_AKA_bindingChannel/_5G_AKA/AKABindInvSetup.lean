/-
  Design document §16: the invariant for `injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev` and
  `injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA.spthy` (5G AKA with binding channels, CCS'18), with Bob
  DyLean's methodology: labels, predicates and the invariants of facts and actions. The rule obligations are
  in `AKABindRulesG1.lean` and `AKABindRulesG2.lean`, `rules_ok` in `AKABindInv.lean`, the uniqueness facts
  (the channel identifier `cid` binds the SEAF's `aia` and `aca` to one HSS session) in `AKABindOrigin.lean`.

  The invariant is the one of the original model (`AKAInvSetup.lean`), cut down to these two lemmas and
  ported to channel facts that carry `cid`. One secret: the subscriber key `k` (corrupt once revealed,
  `Rev(_, <'k', k>)`); every other fresh value is public. Key derivations: `f2`, `f3`, `f4` as secret as `k`;
  `f5`, `f1_star`, `f5_star`, `SHA256` public; `KDF(args)` corrupt once a UE published it as its `RES_star`,
  or, for `K_seaf = KDF(_, <'5G', idSN>)`, once `idSN`'s channels are compromised (the HSS sends `K_seaf` to
  `idSN`); `f1(k, <SQN, RAND>)` once an HSS logged `Src(RAND, AUTN)` for it, `f1(K_seaf, 'SEAF')` once a SEAF
  logged `Running(idSN, supi, <'UE','SEAF',<'K_seaf', K_seaf>>)`, `f1(_, 'UE')` always (a kdf role with these
  labels: what an attacker learns of `f1` was made by the protocol, or its arguments are known).

  A message in a secure channel to `B` is publishable once `B`'s channels are compromised; an `aia`
  message is the honest HSS `A`'s (with the values of its session), or `A`'s channels are compromised and
  the message is publishable. Everything is in the namespace `«5G_aka».BB`, so that the lemmas' module can
  also import the bookkeeping lemmas of `AKABindSourcesProofs.lean` (for `sqn_ue_unique`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».BB

#tamarin_proof_traces roles [("f1", Tamarin.Role.kdf), ("f2", Tamarin.Role.kdf), ("f3", Tamarin.Role.kdf),
  ("f4", Tamarin.Role.kdf), ("f5", Tamarin.Role.kdf), ("f1_star", Tamarin.Role.kdf),
  ("f5_star", Tamarin.Role.kdf), ("KDF", Tamarin.Role.kdf), ("SHA256", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Terms -/

/-- `SNID = <'5G', idSN>`. -/
abbrev snid (sn : Bytes) : Bytes := ⟪pub "5G", sn⟫
/-- `RES_star = KDF(<CK, IK>, <SNID, RES, RAND>)` for the key `k`. -/
abbrev resStar (k R sn : Bytes) : Bytes := KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫)
/-- `K_seaf = KDF(KDF(<CK, IK>, <SNID, SQN ⊕ AK>), SNID)` for the key `k`, `RAND = R` and `SQN = S`. -/
abbrev kseafF (k R sn S : Bytes) : Bytes := KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫), snid sn)
/-- `AUTN = <SQN ⊕ AK, f1(k, <SQN, RAND>)>`. -/
abbrev autn (k R S : Bytes) : Bytes := ⟪xor(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫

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

/-- A UE published `r` as its `RES_star`. -/
def resPub (tr : ExecTrace) (r : Bytes) : Prop :=
  ∃ j a b, ActionAt tr j (LAction.user (Action.Running a b ⟪pub "SEAF", pub "UE", ⟪pub "RES_star", r⟫⟫))

/-- An HSS logged `Src(R, AU)`. -/
def srcAt (tr : ExecTrace) (R AU : Bytes) : Prop := ∃ j, ActionAt tr j (LAction.user (Action.Src R AU))

/-- A SEAF logged `Running(sn, s, <'UE','SEAF',<'K_seaf', K>>)` (it sends `f1(K, 'SEAF')`). -/
def seafRun (tr : ExecTrace) (K : Bytes) : Prop :=
  ∃ j sn s, ActionAt tr j (LAction.user (Action.Running sn s ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", K⟫⟫))

section TLater

variable {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2)
include hle

theorem revOf_later {t : Bytes} (h : revOf tr1 t) : revOf tr2 t :=
  let ⟨j, X, h⟩ := h; ⟨j, X, actionAt_later hle h⟩

theorem scRev_later {X : Bytes} (h : scRev tr1 X) : scRev tr2 X :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

theorem subRel_later {s h k q : Bytes} (h1 : subRel s h k q tr1) : subRel s h k q tr2 :=
  let ⟨p, e1, e2, e3, h1⟩ := h1; ⟨p, e1, e2, e3, actionAt_later hle h1⟩

theorem resPub_later {r : Bytes} (h : resPub tr1 r) : resPub tr2 r :=
  let ⟨j, a, b, h⟩ := h; ⟨j, a, b, actionAt_later hle h⟩

theorem srcAt_later {R AU : Bytes} (h : srcAt tr1 R AU) : srcAt tr2 R AU :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

theorem seafRun_later {K : Bytes} (h : seafRun tr1 K) : seafRun tr2 K :=
  let ⟨j, sn, s, h⟩ := h; ⟨j, sn, s, actionAt_later hle h⟩

end TLater

/-! ## Labels -/

/-- The label of a subscriber key `k`: corrupt once revealed. -/
def kLab (k : Bytes) : Label where
  IsCorrupt tr := revOf tr ⟪pub "k", k⟫
  isCorrupt_mono _ _ hle := revOf_later hle

/-- The protocol's part of the label of `f1(args)`: the MAC of an `AUTN` once an HSS logged its `Src`,
    `f1(K, 'SEAF')` once a SEAF ran on `K`, `f1(K, 'UE')` always. -/
def f1L (args : List Bytes) : Label where
  IsCorrupt tr := (∃ k S R, args = [k, ⟪S, R⟫] ∧ srcAt tr R (autn k R S)) ∨
    (∃ K, args = [K, pub "SEAF"] ∧ seafRun tr K) ∨ (∃ K, args = [K, pub "UE"])
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (fun ⟨k, S, R, e, h⟩ => ⟨k, S, R, e, srcAt_later hle h⟩)
      (Or.imp (fun ⟨K, e, h⟩ => ⟨K, e, seafRun_later hle h⟩) id)

/-- The protocol's part of the label of `KDF(args)`: corrupt once a UE published it as `RES_star`, or, for
    `args = [_, <'5G', idSN>]`, once `idSN`'s channels are compromised. -/
def kdfL (args : List Bytes) : Label where
  IsCorrupt tr := resPub tr (node "KDF" args) ∨ ∃ x sn, args = [x, snid sn] ∧ scRev tr sn
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (resPub_later hle) (fun ⟨x, sn, e, h⟩ => ⟨x, sn, e, scRev_later hle h⟩)

/-- The protocol's part of the labels of key derivations. -/
def kdfLab (h : String) (args : List Bytes) : Label :=
  if h = "f1" then f1L args
  else if h = "KDF" then kdfL args
  else if h = "f5" ∨ h = "f1_star" ∨ h = "f5_star" ∨ h = "SHA256" then Label.pub else Label.secret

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

/-- A multiset union node (a sequence number `SQN`, so `SQN ⊕ AK` is a sum of two atoms). -/
def uN (S : Bytes) : Prop := ∃ L, S = node "union" L

/-- The values of an honest HSS `A`'s session behind `K` and `HX` sent to the SEAF `B` with `RAND = R`:
    `K = K_seaf` and `HX = SHA256(RES_star, RAND)` for a subscriber key of `A` and `B`'s `SNID`, and the HSS
    logged `Src(RAND, AUTN)` for the sequence number `S`. -/
def aiaVals (A B R HX K : Bytes) (tr : ProofTrace) : Prop :=
  ∃ k S supi sqn, K = kseafF k R B S ∧ HX = SHA256(resStar k R B, R) ∧ srcAt tr.erase R (autn k R S) ∧
    subRel supi A k sqn tr.erase ∧ kOk k tr ∧ S.Publishable tr ∧ uN S

/-- An honest HSS `A`'s `aia` message to `B`. -/
def aiaOk (A B m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ ∧ R.Publishable tr ∧ HX.Publishable tr ∧ AU.Publishable tr ∧
    K.Invariant tr ∧ aiaVals A B R HX K tr

/-- A message `m` in the secure channel `cid` from `A` to `B`: publishable once `B`'s channels are
    compromised; publishable (and, for an `aia` message, `A`'s channels compromised: injected), or an honest
    HSS's `aia` message. -/
def chanOk (cid A B m : Bytes) (tr : ProofTrace) : Prop :=
  cid.Publishable tr ∧ m.Invariant tr ∧ (∀ tr', tr ≤ tr' → scRev tr'.erase B → m.Publishable tr') ∧
    ((m.Publishable tr ∧ ∀ x, m = ⟪pub "aia", x⟫ → scRev tr.erase A) ∨ aiaOk A B m tr)

/-- What the SEAF `idSN` keeps of the `aia` from `idHN`: injected (`idHN`'s channels compromised, `K`
    publishable), or the values of an honest HSS session. -/
def seafAia (idSN idHN R HX K : Bytes) (tr : ProofTrace) : Prop :=
  (scRev tr.erase idHN ∧ K.Publishable tr) ∨ aiaVals idHN idSN R HX K tr

/-- What the SEAF keeps after it checked `SHA256(RES_star, RAND)`: the `RES_star` of the HSS session. -/
def seafRes (idSN idHN R RES K : Bytes) (tr : ProofTrace) : Prop :=
  (scRev tr.erase idHN ∧ K.Publishable tr) ∨
    ∃ k S supi sqn, K = kseafF k R idSN S ∧ RES = resStar k R idSN ∧ srcAt tr.erase R (autn k R S) ∧
      subRel supi idHN k sqn tr.erase ∧ kOk k tr ∧ uN S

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

theorem aiaVals_later {A B R HX K : Bytes} (h : aiaVals A B R HX K tr1) : aiaVals A B R HX K tr2 := by
  obtain ⟨k, S, supi, sqn, e1, e2, h1, h2, h3, h4, h5⟩ := h
  exact ⟨k, S, supi, sqn, e1, e2, srcAt_later (erase_later hle) h1, subRel_later (erase_later hle) h2,
    kOk_later hle h3, pub_later hle h4, h5⟩

theorem aiaOk_later {A B m : Bytes} (h : aiaOk A B m tr1) : aiaOk A B m tr2 := by
  obtain ⟨R, HX, K, AU, e, h1, h2, h3, h4, h5⟩ := h
  exact ⟨R, HX, K, AU, e, pub_later hle h1, pub_later hle h2, pub_later hle h3, inv_later' hle h4,
    aiaVals_later hle h5⟩

theorem chanOk_later {cid A B m : Bytes} (h : chanOk cid A B m tr1) : chanOk cid A B m tr2 :=
  ⟨pub_later hle h.1, inv_later' hle h.2.1, fun tr' h2 hs => h.2.2.1 tr' (Trace.le_trans _ _ _ hle h2) hs,
    h.2.2.2.imp (fun ⟨h1, h2⟩ => ⟨pub_later hle h1, fun x e => scRev_later (erase_later hle) (h2 x e)⟩)
      (aiaOk_later hle)⟩

theorem seafAia_later {idSN idHN R HX K : Bytes} (h : seafAia idSN idHN R HX K tr1) :
    seafAia idSN idHN R HX K tr2 :=
  h.imp (fun ⟨h1, h2⟩ => ⟨scRev_later (erase_later hle) h1, pub_later hle h2⟩) (aiaVals_later hle)

theorem seafRes_later {idSN idHN R RES K : Bytes} (h : seafRes idSN idHN R RES K tr1) :
    seafRes idSN idHN R RES K tr2 := by
  rcases h with ⟨h1, h2⟩ | ⟨k, S, supi, sqn, e1, e2, h1, h2, h3, h4⟩
  · exact .inl ⟨scRev_later (erase_later hle) h1, pub_later hle h2⟩
  · exact .inr ⟨k, S, supi, sqn, e1, e2, srcAt_later (erase_later hle) h1, subRel_later (erase_later hle) h2,
      kOk_later hle h3, h4⟩

end Later

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS cid A B m => chanOk cid A B m tr
    | .Sec cid A B m => chanOk cid A B m tr
    | .RcvS cid A B m => chanOk cid A B m tr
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
    | .St_2_SEAF _ idSN SNID cs idHN RAND HX K cid =>
        SNID.Publishable tr ∧ cs.Publishable tr ∧ idHN.Publishable tr ∧ RAND.Publishable tr ∧
          cid.Publishable tr ∧ K.Invariant tr ∧ seafAia idSN idHN RAND HX K tr
    | .St_2_UE _ supi idHN k sqn idSN K =>
        ltkOk supi idHN k sqn tr ∧ K.Invariant tr ∧ ∃ R S, K = kseafF k R idSN S ∧ uN S
    | .St_3_SEAF _ idSN _ _ idHN RAND RES K _ =>
        K.Invariant tr ∧ RES.Publishable tr ∧ seafRes idSN idHN RAND RES K tr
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
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨pub_later hle h1, pub_later hle h2, pub_later hle h3, pub_later hle h4, pub_later hle h5,
        inv_later' hle h6, seafAia_later hle h7⟩
    | St_2_UE => exact ⟨ltkOk_later hle h.1, inv_later' hle h.2.1, h.2.2⟩
    | St_3_SEAF => exact ⟨inv_later' hle h.1, pub_later hle h.2.1, seafRes_later hle h.2.2⟩
    | St_4_SEAF => trivial

/-! ## Invariants of actions -/

/-- `X` is an honest party of the event. -/
def honestIn (X : Bytes) (acts : List (LAction Action)) : Prop := LAction.user (Action.Honest X) ∈ acts

/-- A reveal of a subscriber key also logs the reveals by its SUPI and its home network. -/
def revOk (t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∀ k, t = ⟪pub "k", k⟫ → ∃ supi idHN sqn, subRel supi idHN k sqn tr ∧
    LAction.user (Action.Rev supi ⟪pub "k", k⟫) ∈ acts ∧ LAction.user (Action.Rev idHN ⟪pub "k", k⟫) ∈ acts

/-- A UE's `RES_star`, with its `Running` on its `K_seaf` for the sequence number `S` of the MAC it checked,
    whose `Src` an HSS logged (or its key was revealed by its SUPI). -/
def runOk (t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∀ r, t = ⟪pub "SEAF", pub "UE", ⟪pub "RES_star", r⟫⟫ → ∃ k R sn supi idHN sqn S, r = resStar k R sn ∧
    subRel supi idHN k sqn tr ∧
    LAction.user (Action.Running supi sn ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", kseafF k R sn S⟫⟫) ∈ acts ∧
    (srcAt tr R (autn k R S) ∨ ∃ j, ActionAt tr j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)))

/-- A reveal of some subscriber key by an honest party of the event. -/
def kRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∃ X key j, ActionAt tr j (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧ honestIn X acts

/-- A compromise of the channels of an honest party of the event. -/
def scRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop := ∃ X, scRev tr X ∧ honestIn X acts

/-- What the lemma asks of the SEAF `a`'s `Commit(a, b, <'SEAF','UE',<'K_seaf', x>>)`: a reveal or channel
    compromise of an honest party, or `x` is the `K_seaf` of an HSS session (key `k`, `RAND = R`, sequence
    number `Sq`, its `Src`) and a UE `supiU` of `k` ran on the `K_seaf` of `k`, `R`, `a` and the sequence
    number `S` of the MAC it checked (its `Src`, or `k` revealed by `supiU`). That `b = supiU` (the binding
    channel) and `S = Sq` (one `Src` per `RAND`) are the origin lemmas' part (`AKABindOrigin.lean`). -/
def commitOk (a t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∀ x, t = ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", x⟫⟫ → scRevH acts tr ∨ kRevH acts tr ∨
    ∃ k R Sq S supiU idHNU sqn j, x = kseafF k R a Sq ∧ srcAt tr R (autn k R Sq) ∧ subRel supiU idHNU k sqn tr ∧
      ActionAt tr j (LAction.user (Action.Running supiU a ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", kseafF k R a S⟫⟫)) ∧
      (srcAt tr R (autn k R S) ∨ ∃ j', ActionAt tr j' (LAction.user (Action.Rev supiU ⟪pub "k", k⟫)))

/-- What the lemma asks of the UE `a`'s `CommitConf(a, b, <'UE','SEAF',<'K_seaf', x>>)`: `x` is the UE's
    `K_seaf` (its key of a subscription of `a` to an honest home network), and a SEAF ran on `x` (it sent
    `f1(x, 'SEAF')`), or a reveal or channel compromise of an honest party. -/
def confOk (a b t : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  ∀ x, t = ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", x⟫⟫ →
    (∃ k R S idHN sqn, x = kseafF k R b S ∧ subRel a idHN k sqn tr.erase ∧ kOk k tr ∧ uN S ∧ honestIn idHN acts) ∧
    honestIn a acts ∧ honestIn b acts ∧ (scRevH acts tr.erase ∨ kRevH acts tr.erase ∨ seafRun tr.erase x)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev _ t => revOk t acts tr.erase
    | .Subscribe s h => (∃ p, s = freshAt p ∧ tr.length = p + 3) ∧
        ∃ sqn k, acts = [LAction.user (Action.Subscribe s h), LAction.user (Action.Sqn_Create s h sqn),
          LAction.user (Action.CreateUser s k h)]
    | .Running _ _ t => runOk t acts tr.erase
    | .Commit a _ t => commitOk a t acts tr.erase
    | .CommitConf a b t => confOk a b t acts tr
    | .Injected x => x.Publishable tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## The labels of fresh values (`RuleInvF`) -/

/-- Every fresh value public. -/
def pubL {V : Type} : V → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)
/-- `add_subscription`: `k` (fresh value 1) with its label, `supi` and `sqn_root` public. -/
def subL {V : Type} : V → Nat → (Bytes → Label) × Usage :=
  fun _ i => (fun v => if i = 1 then kLab v else Label.pub, Usage.nothing)

/-! ## Helpers -/

theorem hf1 (a b : Bytes) : f1(a, b) = node "f1" [a, b] := app_free sig_known rfl (by decide)
theorem hf2 (a b : Bytes) : f2(a, b) = node "f2" [a, b] := app_free sig_known rfl (by decide)
theorem hf3 (a b : Bytes) : f3(a, b) = node "f3" [a, b] := app_free sig_known rfl (by decide)
theorem hf4 (a b : Bytes) : f4(a, b) = node "f4" [a, b] := app_free sig_known rfl (by decide)
theorem hf5 (a b : Bytes) : f5(a, b) = node "f5" [a, b] := app_free sig_known rfl (by decide)
theorem hf1s (a b : Bytes) : f1_star(a, b) = node "f1_star" [a, b] := app_free sig_known rfl (by decide)
theorem hf5s (a b : Bytes) : f5_star(a, b) = node "f5_star" [a, b] := app_free sig_known rfl (by decide)
theorem hKDF (a b : Bytes) : KDF(a, b) = node "KDF" [a, b] := app_free sig_known rfl (by decide)
theorem hSHA (a b : Bytes) : SHA256(a, b) = node "SHA256" [a, b] := app_free sig_known rfl (by decide)
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_node sig_known rfl a b
theorem xor2 (a b : Bytes) : xor(a, b) = mkXor [a, b] := app_xor sig_xor [a, b]
theorem hpk (x : Bytes) : pk(x) = node "pk" [x] :=
  app_reserved sig_known (by simp [Semantics.Signature.dhSyms, sig_multiset, sig_dh, sig_xor]) (by decide) (by decide)
theorem union2 (a b : Bytes) : union(a, b) = mkUnion [a, b] := by
  unfold Tamarin.app; simp [sig_multiset]

theorem role_f1 : AppRoles.role "f1" = some .kdf := rfl
theorem role_KDF : AppRoles.role "KDF" = some .kdf := rfl

theorem kdfLab_f1 (args : List Bytes) : kdfLab "f1" args = f1L args := by simp [kdfLab]
theorem kdfLab_KDF (args : List Bytes) : kdfLab "KDF" args = kdfL args := by simp [kdfLab]
theorem kdfLab_secret {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4") (args : List Bytes) :
    kdfLab c args = Label.secret := by
  rcases hc with rfl | rfl | rfl <;> simp [kdfLab]
theorem kdfLab_pub {c : String} (hc : c = "f5" ∨ c = "f1_star" ∨ c = "f5_star" ∨ c = "SHA256") (args : List Bytes) :
    kdfLab c args = Label.pub := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [kdfLab]

/-- The key derivations of this theory. -/
def isKdf (c : String) : Prop :=
  c = "f1" ∨ c = "f2" ∨ c = "f3" ∨ c = "f4" ∨ c = "f5" ∨ c = "f1_star" ∨ c = "f5_star" ∨ c = "KDF" ∨ c = "SHA256"

theorem isKdf_role {c : String} (hc : isKdf c) : AppRoles.role c = some .kdf := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isKdf_res {c : String} (hc : isKdf c) : c ∉ reserved := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A value whose label is corrupt now is publishable. -/
theorem pub_of_corrupt {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hc : (x.label tr).IsCorrupt tr.erase) :
    x.Publishable tr :=
  ⟨hi, fun _ hle _ => (x.label tr).isCorrupt_mono _ _ hle hc⟩

/-- A key derivation of values with the invariant has the invariant. -/
theorem kdf_inv {c : String} (hc : isKdf c) {args : List Bytes} {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) :
    (node c args).Invariant tr :=
  (node_Invariant_kdf (isKdf_role hc) (isKdf_res hc) args tr).2 h

/-- A key derivation with the invariant whose protocol label is corrupt (now) is publishable. -/
theorem kdf_pub {c : String} (hc : isKdf c) {args : List Bytes} {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr)
    (hl : (kdfLab c args).IsCorrupt tr.erase) : (node c args).Publishable tr := by
  refine ⟨kdf_inv hc h, ?_⟩
  intro trL hle _
  rw [node_label_kdf (isKdf_role hc) (isKdf_res hc)]
  simp only [Label.isCorrupt_join]
  left
  exact (kdfLab c args).isCorrupt_mono _ _ hle hl

/-- A public key derivation (`f5`, `f1_star`, `f5_star`, `SHA256`) of values with the invariant. -/
theorem pubkdf_pub {c : String} (hc : c = "f5" ∨ c = "f1_star" ∨ c = "f5_star" ∨ c = "SHA256")
    {args : List Bytes} {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (node c args).Publishable tr := by
  have hk : isKdf c := by rcases hc with rfl | rfl | rfl | rfl <;> simp [isKdf]
  refine kdf_pub hk h ?_
  rw [kdfLab_pub hc]
  exact Label.isCorrupt_pub _

theorem inv2 {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    ∀ x ∈ [a, b], x.Invariant tr := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption

/-- A function symbol applied to two publishable values. -/
theorem app2_pub {f : String} {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by
      first | exact Or.inl (by decide) | exact Or.inr rfl | decide) :
    (Tamarin.app sig f [a, b]).Publishable tr :=
  app_publishable sig_known f [a, b] (by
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
  tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem triple_inv {a b c : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hc : c.Invariant tr) : (⟪a, b, c⟫ : Bytes).Invariant tr :=
  tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption)

theorem quad_inv {a b c d : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hc : c.Invariant tr) (hd : d.Invariant tr) : (⟪a, b, c, d⟫ : Bytes).Invariant tr :=
  tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl) <;> assumption)

/-- The components of a publishable pair. -/
theorem pair_args_pub {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫ : Bytes).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
    tuple_args_publishable sig_known rfl h (by simp) b (by simp)⟩

theorem triple_args_pub {a b c : Bytes} {tr : ProofTrace} (h : (⟪a, b, c⟫ : Bytes).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
    tuple_args_publishable sig_known rfl h (by simp) b (by simp),
    tuple_args_publishable sig_known rfl h (by simp) c (by simp)⟩

theorem quad_args_pub {a b c d : Bytes} {tr : ProofTrace} (h : (⟪a, b, c, d⟫ : Bytes).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr ∧ c.Publishable tr ∧ d.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp),
    tuple_args_publishable sig_known rfl h (by simp) b (by simp),
    tuple_args_publishable sig_known rfl h (by simp) c (by simp),
    tuple_args_publishable sig_known rfl h (by simp) d (by simp)⟩

theorem pair_args_inv {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫ : Bytes).Invariant tr) :
    a.Invariant tr ∧ b.Invariant tr :=
  ⟨tuple_args_Invariant sig_known rfl (xs := [a, b]) h a (by simp),
    tuple_args_Invariant sig_known rfl (xs := [a, b]) h b (by simp)⟩

theorem quad_args_inv {a b c d : Bytes} {tr : ProofTrace} (h : (⟪a, b, c, d⟫ : Bytes).Invariant tr) :
    a.Invariant tr ∧ b.Invariant tr ∧ c.Invariant tr ∧ d.Invariant tr :=
  ⟨tuple_args_Invariant sig_known rfl (xs := [a, b, c, d]) h a (by simp),
    tuple_args_Invariant sig_known rfl (xs := [a, b, c, d]) h b (by simp),
    tuple_args_Invariant sig_known rfl (xs := [a, b, c, d]) h c (by simp),
    tuple_args_Invariant sig_known rfl (xs := [a, b, c, d]) h d (by simp)⟩

theorem pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

theorem triple_inj {a b c a' b' c' : Bytes} (h : (⟪a, b, c⟫ : Bytes) = ⟪a', b', c'⟫) :
    a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj sig_known rfl (xs := [a, b, c]) (ys := [a', b', c']) (by simp) h
  simpa using this

theorem pub_ne_tag {s t : String} (hst : s ≠ t) (x y : Bytes) : (⟪pub s, x⟫ : Bytes) ≠ ⟪pub t, y⟫ :=
  fun e => pub_ne hst (pair_inj e).1

/-- A pair is not a public constant. -/
theorem pair_ne_pub (a b : Bytes) (s : String) : ⟪a, b⟫ ≠ pub s := by
  rw [hpair]; intro h
  have := congrArg (fun x => (Literal.bytesToLiteral x : Option ByteArray)) h
  simp only [bytes_disjoint.lit_node] at this
  simp [Tamarin.pub, Literal.bytesToLiteral_literalToBytes] at this

theorem pubsc_ne (s : String) (x : Bytes) : pub "secureChannel" ≠ ⟪pub s, x⟫ :=
  fun e => pair_ne_pub _ _ _ e.symm

/-- A message that is publishable and not an `aia` message, in a secure channel. -/
theorem chanOk_of_pub {cid A B m : Bytes} {tr : ProofTrace} (hc : cid.Publishable tr) (hm : m.Publishable tr)
    (hne : ∀ x, m ≠ ⟪pub "aia", x⟫) : chanOk cid A B m tr :=
  ⟨hc, hm.1, fun _ hle _ => pub_later hle hm, .inl ⟨hm, fun x e => absurd e (hne x)⟩⟩

/-! ## Multisets and exclusive or -/

theorem ugood_xorArgs {a : Bytes} (h : UGood a) : ∀ y ∈ xorArgs a, UGood y := by
  intro y hy
  unfold xorArgs at hy
  split at hy
  · next x hx =>
    have ha := eq_node_of_view' hx
    split at hy
    · rw [ha] at h; exact h.args y hy
    · split at hy
      · simp at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact h
  · simp only [List.mem_singleton] at hy; subst hy; exact h

theorem ugood_mkXor {args : List Bytes} (h : ∀ a ∈ args, UGood a) : UGood (mkXor args) := by
  have hel : ∀ y ∈ (args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt), UGood y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).subset hy)
    exact ugood_xorArgs (h a ha) y hya
  unfold mkXor
  generalize hc : xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt)) = c
  have hmem : ∀ y ∈ c, UGood y := fun y hy => hel y (mem_of_mem_xorCancel (by rw [hc]; exact hy))
  rcases c with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · exact .app "zero" [] (by decide) (by simp)
  · exact hmem x (by simp)
  · exact .app "xor" _ (by decide) hmem

theorem hU : ∀ n, sig.hasSym "union" n = true → 2 ≤ n := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "union" || 2 ≤ s.arity) = true := by decide
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hall s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd hsn.1 h1
  · omega

/-- Normal values of this signature (multisets and exclusive or) are good for multisets. -/
theorem normal_ugood {b : Bytes} (h : IsNormal sig b) : UGood b := by
  have hd := bytes_disjoint
  have hrhs : sig.rules.all (fun r => rhsSimple r.rhs) = true := by decide
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    unfold Tamarin.app
    by_cases hu : f = "union"
    · subst hu
      simp only [sig_multiset, decide_true, Bool.and_self, ↓reduceIte]
      have h2 := hU _ hs
      have hflat : ∀ y ∈ args.flatMap unionArgs, UGood y ∧ unionArgs y = [y] := by
        intro y hy
        obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
        exact (ih a ha).unionArgs_elems y hya
      have hlen : 2 ≤ (args.flatMap unionArgs).length := by
        refine Nat.le_trans h2 (length_flatMap_ge fun a ha => ?_)
        rcases (ih a ha).unionArgs_cases with he | ⟨hl, -⟩
        · rw [he]; simp
        · omega
      unfold mkUnion
      split
      · next x hx =>
        have := congrArg List.length hx
        rw [List.length_mergeSort, List.length_singleton] at this
        omega
      · next xs hxs =>
        refine .union _ (by rw [List.length_mergeSort]; exact hlen) (fun a ha => ?_) (fun a ha => ?_)
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).1
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).2
    · by_cases hx : f = "xor"
      · subst hx
        simp only [sig_multiset, sig_dh, sig_xor, Bool.true_and, Bool.false_and, decide_true,
          Bool.false_eq_true, ↓reduceIte]
        exact ugood_mkXor ih
      · simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          hu, hx, decide_false]
        cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
        | none => exact .app f args hu ih
        | some b0 =>
          simp only
          obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
          have hsimple : rhsSimple r.rhs = true := List.all_eq_true.1 hrhs r hr
          unfold Semantics.RRule.rewrite? at hrw
          split at hrw
          · next g ps hlhs =>
            split at hrw
            · obtain ⟨sb, hm, rfl⟩ := Option.map_eq_some_iff.1 hrw
              have hgood := matchEquationTerms_good_aux ps (fun p _ => matchEquationTerm_good p) args ih hm (by simp)
              unfold rhsSimple at hsimple
              split at hsimple
              · next n hrhs' =>
                rw [hrhs']
                simp only [instEquationTerm]
                cases hl : sb.lookup n with
                | none => exact .app "⊥" [] (by decide) (by simp)
                | some v => exact hgood (n, v) (lookup_mem hl)
              · next g' hrhs' =>
                rw [hrhs']
                simp only [instEquationTerm, instEquationTerms]
                exact .app g' [] (by simpa using hsimple) (by simp)
              · cases hsimple
            · cases hrw
          · cases hrw

theorem unionArgs_ne_nil {b : Bytes} (h : UGood b) : unionArgs b ≠ [] := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · intro he; rw [he] at hl; simp at hl

/-- The multiset union of two normal values is a union node. -/
theorem union_node {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : uN (union(a, b)) := by
  have h1 := unionArgs_ne_nil (normal_ugood ha)
  have h2 := unionArgs_ne_nil (normal_ugood hb)
  have hl : 2 ≤ ([a, b].flatMap unionArgs).length := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have e1 : 0 < (unionArgs a).length := by cases hh : unionArgs a <;> simp_all
    have e2 : 0 < (unionArgs b).length := by cases hh : unionArgs b <;> simp_all
    omega
  rw [union2]
  unfold mkUnion
  split
  · next x hx =>
    have := congrArg List.length hx
    rw [List.length_mergeSort, List.length_singleton] at this
    omega
  · exact ⟨_, rfl⟩

/-- A sum of two distinct values that are their own only elements is a sum node of exactly both. -/
theorem mkXor2 {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ a ∈ L ∧ b ∈ L ∧ ∀ z ∈ L, z = a ∨ z = b := by
  have hflat : [a, b].flatMap xorArgs = [a, b] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [xa, xb]; rfl
  unfold mkXor
  rw [hflat]
  have hp := List.mergeSort_perm [a, b] (fun a b => compare a b != .gt)
  generalize List.mergeSort [a, b] (fun a b => compare a b != .gt) = M at hp ⊢
  have hl := hp.length_eq
  match M, hl, hp with
  | [x, y], _, hp =>
    have hxy : x ≠ y := by
      intro e
      subst e
      have hnd : [x, x].Nodup := hp.nodup_iff.2 (by simp [hne])
      simp at hnd
    have hc : compare x y ≠ .eq := fun h => hxy (compare_eq_iff.1 h)
    have hcx : xorCancel [x, y] = [x, y] := by
      simp only [xorCancel, List.foldr, xorStep]
      simp [hc]
    rw [hcx]
    refine ⟨[x, y], rfl, hp.symm.subset (by simp), hp.symm.subset (by simp), fun z hz => ?_⟩
    have := hp.subset hz
    simpa using this

/-- `SQN ⊕ AK` for a union node `SQN` is a sum node of `SQN` and `AK`. -/
theorem xor_uN {S k R : Bytes} (hS : uN S) :
    ∃ L, xor(S, f5(k, R)) = node "xor" L ∧ S ∈ L ∧ ∀ z ∈ L, z = S ∨ z = f5(k, R) := by
  obtain ⟨L0, rfl⟩ := hS
  have xf : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have x1 : XAtom (node "union" L0) := xorArgs_node (by decide) (by decide)
  have hne : node "union" L0 ≠ f5(k, R) := by rw [hf5]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨M, hM, hm, -, hall⟩ := mkXor2 x1 xf hne
  exact ⟨M, by rw [xor2]; exact hM, hm, hall⟩

/-- `SQN ⊕ AK` for a union node `SQN` is not a pair. -/
theorem xor_ne_pair {S k R : Bytes} (hS : uN S) (a b : Bytes) : xor(S, f5(k, R)) ≠ ⟪a, b⟫ := by
  obtain ⟨L, hL, -, -⟩ := xor_uN (k := k) (R := R) hS
  rw [hL, hpair]
  intro h
  exact absurd (node_inj h).1 (by decide)

/-- `SQN ⊕ AK = SQN' ⊕ AK` for union nodes `SQN`, `SQN'`: `SQN = SQN'`. -/
theorem xor_cancel {S S' k R : Bytes} (hS : uN S) (hS' : uN S') (e : xor(S, f5(k, R)) = xor(S', f5(k, R))) :
    S = S' := by
  obtain ⟨M1, hM1, -, hall1⟩ := xor_uN (k := k) (R := R) hS
  obtain ⟨M2, hM2, hmem2, -⟩ := xor_uN (k := k) (R := R) hS'
  rw [hM1, hM2] at e
  have hM := (node_inj e).2
  rw [← hM] at hmem2
  rcases hall1 _ hmem2 with h | h
  · exact h.symm
  · obtain ⟨L, rfl⟩ := hS'
    rw [hf5] at h
    exact absurd (node_inj h).1 (by decide)

/-- `SQN ⊕ AK` for a union `SQN` of two normal values: `SQN` is a union node, and an element of the sum. -/
theorem xor_union {a b k R : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    uN (union(a, b)) ∧ union(a, b) ∈ xorArgs (xor(union(a, b), f5(k, R))) := by
  have hu := union_node ha hb
  obtain ⟨L', hL', hmem, -⟩ := xor_uN (k := k) (R := R) hu
  refine ⟨hu, ?_⟩
  rw [hL', xorArgs_xor]
  exact hmem

/-! ## Injectivity of the derivations -/

/-- `K_seaf` determines the key, `RAND`, the serving network and `SQN ⊕ AK`. -/
theorem kseafF_inj {k R sn S k' R' sn' S' : Bytes} (e : kseafF k R sn S = kseafF k' R' sn' S') :
    k = k' ∧ R = R' ∧ sn = sn' ∧ xor(S, f5(k, R)) = xor(S', f5(k', R')) := by
  simp only [kseafF, hKDF] at e
  have e1 := (node_inj e).2
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e2, e3⟩ := e1
  have e4 := (node_inj e2).2
  simp only [List.cons.injEq, and_true] at e4
  obtain ⟨e5, e6⟩ := e4
  have e7 := (pair_inj e5).1
  rw [hf3, hf3] at e7
  have e8 := (node_inj e7).2
  simp only [List.cons.injEq, and_true] at e8
  obtain ⟨rfl, rfl⟩ := e8
  obtain ⟨-, rfl⟩ := pair_inj e3
  exact ⟨rfl, rfl, rfl, (pair_inj e6).2⟩

/-- `K_seaf` for union nodes `SQN` determines `SQN`. -/
theorem kseafF_inj' {k R sn S k' R' sn' S' : Bytes} (hS : uN S) (hS' : uN S')
    (e : kseafF k R sn S = kseafF k' R' sn' S') : k = k' ∧ R = R' ∧ sn = sn' ∧ S = S' := by
  obtain ⟨rfl, rfl, rfl, ex⟩ := kseafF_inj e
  exact ⟨rfl, rfl, rfl, xor_cancel hS hS' ex⟩

/-- `RES_star` determines the key, `RAND` and the serving network. -/
theorem resStar_inj {k R sn k' R' sn' : Bytes} (e : resStar k R sn = resStar k' R' sn') :
    k = k' ∧ R = R' ∧ sn = sn' := by
  simp only [resStar, hKDF] at e
  have e1 := (node_inj e).2
  simp only [List.cons.injEq, and_true] at e1
  have e7 := (pair_inj e1.1).1
  rw [hf3, hf3] at e7
  have e8 := (node_inj e7).2
  simp only [List.cons.injEq, and_true] at e8
  obtain ⟨rfl, rfl⟩ := e8
  have e9 := (triple_inj e1.2).1
  exact ⟨rfl, rfl, (pair_inj e9).2⟩

/-- `AUTN` determines `SQN` (its MAC). -/
theorem autn_inj {k R S S' : Bytes} (e : autn k R S = autn k R S') : S = S' := by
  have e1 := (pair_inj e).2
  rw [hf1, hf1] at e1
  have e2 := (node_inj e1).2
  simp only [List.cons.injEq, and_true, true_and] at e2
  exact (pair_inj e2).1

/-! ## Corrupt labels -/

/-- `f2`, `f3`, `f4` of the key `k` are corrupt only if `k` is. -/
theorem fk_corrupt {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4") {k R : Bytes} {tr : ProofTrace}
    {trL : ExecTrace} (h : ((node c [k, R]).label tr).IsCorrupt trL) : (k.label tr).IsCorrupt trL := by
  have hk : isKdf c := by rcases hc with rfl | rfl | rfl <;> simp [isKdf]
  rcases kdf_corrupt (isKdf_role hk) (isKdf_res hk) h with h1 | h1
  · change (kdfLab c [k, R]).IsCorrupt trL at h1
    rw [kdfLab_secret hc] at h1
    exact absurd h1 (Label.not_isCorrupt_secret _)
  · exact h1 k (by simp)

/-- A pair `<CK, IK>` of the key `k` is corrupt only if `k` is. -/
theorem ckik_corrupt {k R : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((⟪f3(k, R), f4(k, R)⟫ : Bytes).label tr).IsCorrupt trL) : (k.label tr).IsCorrupt trL := by
  have := tuple_corrupt sig_known rfl (xs := [f3(k, R), f4(k, R)]) h (f3(k, R)) (by simp)
  rw [hf3] at this
  exact fk_corrupt (.inr (.inl rfl)) this

/-- **`RES_star` is corrupt only if a UE published it, or its key is corrupt.** -/
theorem resStar_corrupt {k R sn : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((resStar k R sn).label tr).IsCorrupt trL) : resPub trL (resStar k R sn) ∨ (k.label tr).IsCorrupt trL := by
  have e : resStar k R sn = node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫] := hKDF _ _
  rw [e] at h ⊢
  rcases kdf_corrupt role_KDF (by decide) h with h1 | h1
  · change (kdfLab "KDF" _).IsCorrupt trL at h1
    rw [kdfLab_KDF] at h1
    rcases h1 with h1 | ⟨x, s, he, -⟩
    · exact .inl h1
    · exfalso
      simp only [List.cons.injEq, and_true] at he
      have := tuple_head (r := [R]) (r' := []) (he.2.trans rfl)
      exact pair_ne_pub _ _ _ this
  · exact .inr (ckik_corrupt (R := R) (h1 ⟪f3(k, R), f4(k, R)⟫ (by simp)))

/-- **`K_seaf` is corrupt only if its serving network's channels are compromised, a UE published it or its
    inner derivation as `RES_star`, or its key is corrupt.** -/
theorem kseafF_corrupt {k R sn S : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((kseafF k R sn S).label tr).IsCorrupt trL) :
    scRev trL sn ∨ resPub trL (kseafF k R sn S) ∨
      resPub trL (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫)) ∨ (k.label tr).IsCorrupt trL := by
  have e : kseafF k R sn S = node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫), snid sn] :=
    hKDF _ _
  rw [e] at h
  rcases kdf_corrupt role_KDF (by decide) h with h1 | h1
  · change (kdfLab "KDF" _).IsCorrupt trL at h1
    rw [kdfLab_KDF] at h1
    rcases h1 with h1 | ⟨x, s', he, hs⟩
    · exact .inr (.inl (e ▸ h1))
    · simp only [List.cons.injEq, and_true] at he
      have := (pair_inj he.2).2
      subst this
      exact .inl hs
  · have hi := h1 (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫)) (by simp)
    have e2 : KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫) =
        node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫] := hKDF _ _
    rw [e2] at hi
    rcases kdf_corrupt role_KDF (by decide) hi with h2 | h2
    · change (kdfLab "KDF" _).IsCorrupt trL at h2
      rw [kdfLab_KDF] at h2
      rcases h2 with h2 | ⟨x, s', he, -⟩
      · exact .inr (.inr (.inl (e2 ▸ h2)))
      · exfalso
        simp only [List.cons.injEq, and_true] at he
        have := tuple_head (r := []) (r' := []) (he.2.trans rfl)
        exact pair_ne_pub _ _ _ this
    · exact .inr (.inr (.inr (ckik_corrupt (R := R) (h2 ⟪f3(k, R), f4(k, R)⟫ (by simp)))))

/-- A `RES_star` is not a `K_seaf`, nor (for a union node `SQN`) its inner derivation. -/
theorem resStar_ne_kseaf {k R sn S k' R' sn' : Bytes} (hS : uN S) :
    resStar k' R' sn' ≠ kseafF k R sn S ∧
      resStar k' R' sn' ≠ KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simp only [resStar, kseafF, hKDF] at e
    have := (node_inj e).2
    simp only [List.cons.injEq, and_true] at this
    have h1 := this.1
    rw [hpair] at h1
    exact absurd (node_inj h1).1 (by decide)
  · simp only [resStar, hKDF] at e
    have := (node_inj e).2
    simp only [List.cons.injEq, and_true] at this
    have h2 := this.2
    rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h2
    have h3 := (node_inj h2).2
    simp only [List.cons.injEq, and_true] at h3
    exact xor_ne_pair hS _ _ (by rw [hpair]; simpa [tuple] using h3.2.symm)

/-- **A known `f1(K, 'SEAF')`**: a SEAF ran on `K`, or `K` is corrupt. -/
theorem macSeaf_corrupt {K : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((f1(K, pub "SEAF")).label tr).IsCorrupt trL) : seafRun trL K ∨ (K.label tr).IsCorrupt trL := by
  rw [hf1] at h
  rcases kdf_corrupt role_f1 (by decide) h with h1 | h1
  · change (kdfLab "f1" _).IsCorrupt trL at h1
    rw [kdfLab_f1] at h1
    rcases h1 with ⟨k, S, R, e, -⟩ | ⟨K', e, hs⟩ | ⟨K', e⟩
    · simp only [List.cons.injEq, and_true] at e
      exact absurd e.2.symm (pair_ne_pub _ _ _)
    · simp only [List.cons.injEq, and_true] at e
      subst e; exact .inl hs
    · simp only [List.cons.injEq, and_true] at e
      exact absurd (pub_eq_pub.1 e.2) (by decide)
  · exact .inr (h1 K (by simp))

/-- **A known MAC `f1(k, <S, R>)`**: an HSS logged its `Src`, or `k` is corrupt. -/
theorem macAutn_corrupt {k S R : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((f1(k, ⟪S, R⟫)).label tr).IsCorrupt trL) : srcAt trL R (autn k R S) ∨ (k.label tr).IsCorrupt trL := by
  rw [hf1] at h
  rcases kdf_corrupt role_f1 (by decide) h with h1 | h1
  · change (kdfLab "f1" _).IsCorrupt trL at h1
    rw [kdfLab_f1] at h1
    rcases h1 with ⟨k', S', R', e, hs⟩ | ⟨K', e, -⟩ | ⟨K', e⟩
    · simp only [List.cons.injEq, and_true] at e
      obtain ⟨rfl, e2⟩ := e
      obtain ⟨rfl, rfl⟩ := pair_inj e2
      exact .inl hs
    · simp only [List.cons.injEq, and_true] at e
      exact absurd e.2 (pair_ne_pub _ _ _)
    · simp only [List.cons.injEq, and_true] at e
      exact absurd e.2 (pair_ne_pub _ _ _)
  · exact .inr (h1 k (by simp))

/-! ## Invariants of the derivations -/

theorem snid_inv {sn : Bytes} {tr : ProofTrace} (h : sn.Invariant tr) : (snid sn).Invariant tr :=
  pair_inv (pub_publishable "5G" tr).1 h

theorem f_inv {c : String} (hc : isKdf c) {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr)
    (hb : b.Invariant tr) : (node c [a, b]).Invariant tr :=
  kdf_inv hc (inv2 ha hb)

theorem xor_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xor(a, b)).Invariant tr := (app2_pub ha hb).1

theorem f5_pub {k R : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr) :
    (f5(k, R)).Publishable tr := by
  rw [hf5]; exact pubkdf_pub (by decide) (inv2 hk hR)

theorem ckik_inv {k R : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr) :
    (⟪f3(k, R), f4(k, R)⟫ : Bytes).Invariant tr := by
  rw [hf3, hf4]
  exact pair_inv (f_inv (by simp [isKdf]) hk hR) (f_inv (by simp [isKdf]) hk hR)

theorem resStar_inv {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) : (resStar k R sn).Invariant tr := by
  show (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫)).Invariant tr
  rw [hKDF]
  refine f_inv (by simp [isKdf]) (ckik_inv hk hR) (triple_inv (snid_inv hsn) ?_ hR)
  rw [hf2]; exact f_inv (by simp [isKdf]) hk hR

theorem kseafF_inv {k R sn S : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) (hS : S.Publishable tr) : (kseafF k R sn S).Invariant tr := by
  show (KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xor(S, f5(k, R))⟫), snid sn)).Invariant tr
  rw [hKDF, hKDF]
  exact f_inv (by simp [isKdf]) (f_inv (by simp [isKdf]) (ckik_inv hk hR)
    (pair_inv (snid_inv hsn) (xor_inv hS (f5_pub hk hR)))) (snid_inv hsn)

/-- `SHA256(RES_star, RAND)` of values with the invariant is publishable. -/
theorem hx_pub {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) : (SHA256(resStar k R sn, R)).Publishable tr := by
  rw [hSHA]; exact pubkdf_pub (by decide) (inv2 (resStar_inv hk hR hsn) hR)

end «5G_aka».BB
