/- Binding-channel agreement invariant and origin proofs for the printed models.
Adapted from AKABindInvSetup, AKABindRulesG1/G2, AKABindInv and AKABindOrigin.
The exported rules expand local definitions, flatten tuples and permute the
arguments of XOR and multiset union. Check all obligations in this theory. -/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.Theory
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.Traces.Origin
import TamarinDyLean.Replay.Checks

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».BB

scoped instance bindingTrace : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

/-! # From `AKABindInvSetup.lean` -/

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
abbrev kseafF (k R sn S : Bytes) : Bytes := KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫), snid sn)
/-- `AUTN = <SQN ⊕ AK, f1(k, <SQN, RAND>)>`. -/
abbrev autn (k R S : Bytes) : Bytes := ⟪xorr(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫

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
theorem hSHA (a b : Bytes) : SHA256(a, b) = node "SHA256" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_nodeAC sig_knownAC rfl a b
theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := by
  rw [← mkAC_xorr]; exact (app_acSym sig_knownAC (s := xorrSym) (by decide) [a, b]).2

theorem xorArgsU_publishable {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) : ∀ a ∈ xorArgsU b, a.Publishable tr := by
  rw [← acArgs_xorr]; exact acArgs_publishable (s := xorrSym) (by decide) (by decide) (by decide) h

theorem mkXorU_publishable {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkXorU args).Publishable tr := by
  rw [← mkAC_xorr]; exact mkAC_publishable (s := xorrSym) (by decide) (by decide) (by decide) (by decide) h
theorem hpk (x : Bytes) : pk(x) = node "pk" [x] :=
  app_reservedAC sig_knownAC (by simp [Semantics.Signature.dhSyms, sig_multiset, sig_dh, sig_xor]) (by decide) (by decide)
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

theorem pair_args_inv {a b : Bytes} {tr : ProofTrace} (h : (⟪a, b⟫ : Bytes).Invariant tr) :
    a.Invariant tr ∧ b.Invariant tr :=
  ⟨tuple_args_InvariantAC sig_knownAC rfl (xs := [a, b]) h a (by simp),
    tuple_args_InvariantAC sig_knownAC rfl (xs := [a, b]) h b (by simp)⟩

theorem quad_args_inv {a b c d : Bytes} {tr : ProofTrace} (h : (⟪a, b, c, d⟫ : Bytes).Invariant tr) :
    a.Invariant tr ∧ b.Invariant tr ∧ c.Invariant tr ∧ d.Invariant tr :=
  ⟨tuple_args_InvariantAC sig_knownAC rfl (xs := [a, b, c, d]) h a (by simp),
    tuple_args_InvariantAC sig_knownAC rfl (xs := [a, b, c, d]) h b (by simp),
    tuple_args_InvariantAC sig_knownAC rfl (xs := [a, b, c, d]) h c (by simp),
    tuple_args_InvariantAC sig_knownAC rfl (xs := [a, b, c, d]) h d (by simp)⟩

theorem pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj_of_free pair_free (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

theorem triple_inj {a b c a' b' c' : Bytes} (h : (⟪a, b, c⟫ : Bytes) = ⟪a', b', c'⟫) :
    a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj_of_free pair_free (xs := [a, b, c]) (ys := [a', b', c']) (by simp) h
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

theorem ugood_xorArgs {a : Bytes} (h : UGood a) : ∀ y ∈ xorArgsU a, UGood y := by
  intro y hy
  unfold xorArgsU at hy
  split at hy
  · next x hx =>
    have ha := eq_node_of_view' hx
    split at hy
    · rw [ha] at h; exact h.args y hy
    · split at hy
      · simp at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact h
  · simp only [List.mem_singleton] at hy; subst hy; exact h

theorem ugood_mkXor {args : List Bytes} (h : ∀ a ∈ args, UGood a) : UGood (mkXorU args) := by
  have hel : ∀ y ∈ (args.flatMap xorArgsU).mergeSort (fun a b => compare a b != .gt), UGood y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).subset hy)
    exact ugood_xorArgs (h a ha) y hya
  unfold mkXorU
  generalize hc : xorCancel ((args.flatMap xorArgsU).mergeSort (fun a b => compare a b != .gt)) = c
  have hmem : ∀ y ∈ c, UGood y := fun y hy => hel y (mem_of_mem_xorCancel (by rw [hc]; exact hy))
  rcases c with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · exact .app "zeroo" [] (by decide) (by simp)
  · exact hmem x (by simp)
  · exact .app "xorr" _ (by decide) hmem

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
    · simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hu, decide_false, Bool.and_false]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none =>
        have ac : sig.ac = [xorrSym] := rfl
        cases hac : sig.acSym? f with
        | some s =>
          have mem : s ∈ sig.ac := List.mem_of_find?_eq_some hac
          rw [ac, List.mem_singleton] at mem
          subst s
          simp only [mkAC_xorr]
          exact ugood_mkXor ih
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
theorem mkXor2 {a b : Bytes} (xa : XAtomU a) (xb : XAtomU b) (hne : a ≠ b) :
    ∃ L, mkXorU [a, b] = node "xorr" L ∧ a ∈ L ∧ b ∈ L ∧ ∀ z ∈ L, z = a ∨ z = b := by
  have hflat : [a, b].flatMap xorArgsU = [a, b] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [xa, xb]; rfl
  unfold mkXorU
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
    ∃ L, xorr(S, f5(k, R)) = node "xorr" L ∧ S ∈ L ∧ ∀ z ∈ L, z = S ∨ z = f5(k, R) := by
  obtain ⟨L0, rfl⟩ := hS
  have xf : XAtomU (f5(k, R)) := by rw [hf5]; exact xorArgs_nodeU (by decide) (by decide)
  have x1 : XAtomU (node "union" L0) := xorArgs_nodeU (by decide) (by decide)
  have hne : node "union" L0 ≠ f5(k, R) := by rw [hf5]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨M, hM, hm, -, hall⟩ := mkXor2 x1 xf hne
  exact ⟨M, by rw [xor2]; exact hM, hm, hall⟩

/-- `SQN ⊕ AK` for a union node `SQN` is not a pair. -/
theorem xor_ne_pair {S k R : Bytes} (hS : uN S) (a b : Bytes) : xorr(S, f5(k, R)) ≠ ⟪a, b⟫ := by
  obtain ⟨L, hL, -, -⟩ := xor_uN (k := k) (R := R) hS
  rw [hL, hpair]
  intro h
  exact absurd (node_inj h).1 (by decide)

/-- `SQN ⊕ AK = SQN' ⊕ AK` for union nodes `SQN`, `SQN'`: `SQN = SQN'`. -/
theorem xor_cancel {S S' k R : Bytes} (hS : uN S) (hS' : uN S') (e : xorr(S, f5(k, R)) = xorr(S', f5(k, R))) :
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
    uN (union(a, b)) ∧ union(a, b) ∈ xorArgsU (xorr(union(a, b), f5(k, R))) := by
  have hu := union_node ha hb
  obtain ⟨L', hL', hmem, -⟩ := xor_uN (k := k) (R := R) hu
  refine ⟨hu, ?_⟩
  rw [hL', xorArgs_xorU]
  exact hmem

/-! ## Injectivity of the derivations -/

/-- `K_seaf` determines the key, `RAND`, the serving network and `SQN ⊕ AK`. -/
theorem kseafF_inj {k R sn S k' R' sn' S' : Bytes} (e : kseafF k R sn S = kseafF k' R' sn' S') :
    k = k' ∧ R = R' ∧ sn = sn' ∧ xorr(S, f5(k, R)) = xorr(S', f5(k', R')) := by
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
  have := tuple_corruptAC sig_knownAC rfl (xs := [f3(k, R), f4(k, R)]) h (f3(k, R)) (by simp)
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
      resPub trL (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫)) ∨ (k.label tr).IsCorrupt trL := by
  have e : kseafF k R sn S = node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫), snid sn] :=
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
  · have hi := h1 (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫)) (by simp)
    have e2 : KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫) =
        node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫] := hKDF _ _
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
      resStar k' R' sn' ≠ KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫) := by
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
    rw [tuple_cons_of_free pair_free, tuple_cons_of_free pair_free] at h2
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
    (xorr(a, b)).Invariant tr := (app2_pub ha hb).1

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
  show (KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, xorr(S, f5(k, R))⟫), snid sn)).Invariant tr
  rw [hKDF, hKDF]
  exact f_inv (by simp [isKdf]) (f_inv (by simp [isKdf]) (ckik_inv hk hR)
    (pair_inv (snid_inv hsn) (xor_inv hS (f5_pub hk hR)))) (snid_inv hsn)

/-- `SHA256(RES_star, RAND)` of values with the invariant is publishable. -/
theorem hx_pub {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) : (SHA256(resStar k R sn, R)).Publishable tr := by
  rw [hSHA]; exact pubkdf_pub (by decide) (inv2 (resStar_inv hk hR hsn) hR)

private theorem nest6 (a b c d e f : Bytes) :
    (⟪a, b, c, d, e, f⟫ : Bytes) = ⟪a, ⟪b, c, d, ⟪e, f⟫⟫⟫ := rfl

private theorem node_eq {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

theorem mask_union (k r a b : Bytes) :
    xorr(f5(k, r), union(a, b)) = xorr(union(a, b), f5(k, r)) := by
  rw [xor2, xor2]
  apply mkXor_eq_of_parityU
  intro x
  simp [List.count_append, Nat.add_comm]

theorem printed_flat (a b c d : Bytes) : (⟪a, b, ⟪c, d⟫⟫ : Bytes) = ⟪a, b, c, d⟫ := rfl

/-! # From `AKABindRulesG1.lean` -/

/-! ## Helpers -/

theorem union_args_pub {a b : Bytes} {tr : ProofTrace} (h : (union(a, b)).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr := by
  rw [union2] at h
  exact ⟨mkUnion_args_publishable h a (by simp), mkUnion_args_publishable h b (by simp)⟩

/-- A commit whose role is not the SEAF's. -/
theorem commitOk_ne1 {s : String} (hs : s ≠ "SEAF") {c d y a : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : commitOk a ⟪pub s, c, d, y⟫ acts tr :=
  fun _ e => absurd (triple_inj e).1 (pub_ne hs)

/-- A commit whose partner is not the UE. -/
theorem commitOk_ne2 {s : String} (hs : s ≠ "UE") {c d y a : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : commitOk a ⟪c, pub s, d, y⟫ acts tr :=
  fun _ e => absurd (triple_inj e).2.1 (pub_ne hs)

/-- A commit on something other than `K_seaf`. -/
theorem commitOk_ne3 {s : String} (hs : s ≠ "K_seaf") {c d y a : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : commitOk a ⟪c, d, pub s, y⟫ acts tr :=
  fun _ e => absurd (pair_inj (triple_inj e).2.2).1 (pub_ne hs)

/-- A key confirmation whose role is not the UE's. -/
theorem confOk_ne1 {s : String} (hs : s ≠ "UE") {c d y a b : Bytes} {acts : List (LAction Action)}
    {tr : ProofTrace} : confOk a b ⟪pub s, c, d, y⟫ acts tr :=
  fun _ e => absurd (triple_inj e).1 (pub_ne hs)

/-- A key confirmation whose partner is not the SEAF. -/
theorem confOk_ne2 {s : String} (hs : s ≠ "SEAF") {c d y a b : Bytes} {acts : List (LAction Action)}
    {tr : ProofTrace} : confOk a b ⟪c, pub s, d, y⟫ acts tr :=
  fun _ e => absurd (triple_inj e).2.1 (pub_ne hs)

/-- A key confirmation on something other than `K_seaf`. -/
theorem confOk_ne3 {s : String} (hs : s ≠ "K_seaf") {c d y a b : Bytes} {acts : List (LAction Action)}
    {tr : ProofTrace} : confOk a b ⟪c, d, pub s, y⟫ acts tr :=
  fun _ e => absurd (pair_inj (triple_inj e).2.2).1 (pub_ne hs)

/-- A `Running` whose partner role is not the SEAF. -/
theorem runOk_ne1 {s : String} (hs : s ≠ "SEAF") {c d y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪pub s, c, d, y⟫ acts tr :=
  fun _ e => absurd (triple_inj e).1 (pub_ne hs)

/-- A `Running` whose role is not the UE's. -/
theorem runOk_ne2 {s : String} (hs : s ≠ "UE") {c d y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪c, pub s, d, y⟫ acts tr :=
  fun _ e => absurd (triple_inj e).2.1 (pub_ne hs)

/-- A `Running` on something other than `RES_star`. -/
theorem runOk_ne3 {s : String} (hs : s ≠ "RES_star") {c d y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪c, d, pub s, y⟫ acts tr :=
  fun _ e => absurd (pair_inj (triple_inj e).2.2).1 (pub_ne hs)

/-! ## Channels -/

theorem send_secure_ok : RuleInvF send_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.cid σ.A σ.B σ.m))) (by simp [send_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.cid σ.A σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
    intro c hc
    simp only [send_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem receive_secure_ok : RuleInvF receive_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [receive_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.cid σ.A σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
    intro c hc
    simp only [receive_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem secureChannel_compromised_in_ok : RuleInvF secureChannel_compromised_in pubL :=
  ⟨by
    intro σ hs fr tr _ _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In ⟪σ.cid, σ.A, σ.B, σ.x⟫)) (by simp [secureChannel_compromised_in])
    simp only [Prem.fact, stateInv_In] at h1
    obtain ⟨hc, -, -, hx⟩ := quad_args_pub h1
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [secureChannel_compromised_in]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [secureChannel_compromised_in, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact fun k e => absurd e (pubsc_ne _ _)
      · exact hx
    · intro c hc'
      simp only [secureChannel_compromised_in, List.mem_singleton] at hc'
      subst hc'
      have hsc : scRev tr'.erase σ.A :=
        ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_in])⟩
      exact ⟨pub_later hle hc, (pub_later hle hx).1, fun _ hle2 _ => pub_later hle2 (pub_later hle hx),
        .inl ⟨pub_later hle hx, fun _ _ => hsc⟩⟩⟩

theorem secureChannel_compromised_out_ok : RuleInvF secureChannel_compromised_out pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : chanOk σ.cid σ.A σ.B σ.m tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_singleton] at ha
    subst ha
    exact fun k e => absurd e (pubsc_ne _ _)
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho
    subst ho
    exact pair_pub (pub_later hle h1.1) (h1.2.2.1 tr' hle
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_out])⟩)⟩

/-! ## Initialisation and subscriptions -/

theorem init_servNet_ok : RuleInvF init_servNet pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_servNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [init_servNet, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact pair_pub (pub_publishable _ _) (pub_label h0'.1 h0'.2.1)
  · intro o ho
    simp only [init_servNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    exact pair_pub (pub_publishable _ _) (pub_label h0'.1 h0'.2.1)⟩

theorem init_homeNet_ok : RuleInvF init_homeNet pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_homeNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    have hsk : (init_homeNet.sk_HN fr).Publishable tr' := pub_label h0'.1 h0'.2.1
    have hid : (init_homeNet.idHN fr).Publishable tr' := pub_label h1'.1 h1'.2.1
    have hp : (pk(init_homeNet.sk_HN fr)).Publishable tr' := by rw [hpk]; exact pk_publishable h0'.1
    intro c hc
    simp only [init_homeNet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hid, hsk⟩
    · exact hp
  · intro o ho
    simp only [init_homeNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    exact pair_pub (pub_label h1'.1 h1'.2.1) (by rw [hpk]; exact pk_publishable h0'.1)⟩

theorem add_subscription_ok : RuleInvF add_subscription subL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have hH := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [add_subscription])
  simp only [Prem.fact, stateInv_user] at hH
  have hH : σ.idHN.Publishable tr ∧ σ.sk_HN.Publishable tr := hH
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have h2 := hfr 2 (by decide)
  simp only [subL, ite_true, ite_false, Nat.zero_ne_one, show (2 : Nat) ≠ 1 by decide] at h0 h1 h2
  have hp0 := (hpos 0 (by decide)).2
  have hp1 := (hpos 1 (by decide)).2
  have hp2 := (hpos 2 (by decide)).2
  have hlen : tr.length - add_subscription.nFresh + 3 = tr.length := by
    have hw : (freshAt (tr.length - add_subscription.nFresh + 2)).Invariant tr := by rw [← hp2]; exact h2.1
    have := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ hw)
    simp only [add_subscription] at this ⊢
    omega
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [add_subscription]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [add_subscription, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨⟨_, hp0, hlen.symm⟩, _, _, rfl⟩
    · trivial
    · trivial
  · have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    have h2' := lift3 hle h2
    have hsub : subRel (add_subscription.supi fr) σ.idHN (add_subscription.k fr) (add_subscription.sqn_root fr)
        tr'.erase := by
      refine ⟨tr.length - add_subscription.nFresh + 0, hp0, hp1, hp2, ?_⟩
      rw [show tr.length - add_subscription.nFresh + 0 + 3 = tr.length by
        simp only [add_subscription] at hlen ⊢; omega]
      exact actionAt_of_loggedAt hlog (by simp [add_subscription])
    have hsqn : (add_subscription.sqn_root fr).Publishable tr' := pub_label h2'.1 h2'.2.1
    have hu : (union(pub "1", add_subscription.sqn_root fr)).Publishable tr' := app2_pub (pub_publishable _ _) hsqn
    intro c hc
    simp only [add_subscription, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨hsub, ⟨h1'.1, h1'.2.1, h1'.2.2, (hpos 1 (by decide)).1⟩, pub_label h0'.1 h0'.2.1, hsqn,
        pub_later hle hH.1⟩
    · exact ⟨hu, pub_publishable _ _⟩
    · exact ⟨hu, pub_publishable _ _⟩⟩

/-! ## Reveals -/

theorem reveal_Ltk_Sym_ok : RuleInvF reveal_Ltk_Sym pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [reveal_Ltk_Sym])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have hrev : revOk ⟪pub "k", σ.k⟫ ((reveal_Ltk_Sym.actions σ fr).map LAction.user) tr.erase := by
    intro k e
    obtain ⟨-, rfl⟩ := pair_inj e
    exact ⟨σ.supi, σ.idHN, σ.sqn_root, h1.1, by simp [reveal_Ltk_Sym], by simp [reveal_Ltk_Sym]⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_Ltk_Sym], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_Ltk_Sym, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrev
    · exact hrev
  · intro o ho
    simp only [reveal_Ltk_Sym, List.mem_singleton] at ho
    subst ho
    have hk := kOk_later hle h1.2.1
    refine pub_of_corrupt hk.1 ?_
    rw [hk.2.1]
    exact ⟨tr.length, σ.supi, actionAt_of_loggedAt hlog (by simp [reveal_Ltk_Sym])⟩⟩

theorem reveal_Ltk_Sqn_ok : RuleInvF reveal_Ltk_Sqn pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
      (by simp [reveal_Ltk_Sqn])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
    have hrev : ∀ acts, revOk ⟪pub "sqn", σ.sqn_root⟫ acts tr.erase := fun acts k e =>
      absurd e (pub_ne_tag (by decide) _ _)
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_Ltk_Sqn], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_Ltk_Sqn, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrev _
      · exact hrev _
    · intro o ho
      simp only [reveal_Ltk_Sqn, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2.2.2.1⟩

theorem reveal_Ltk_supi_ok : RuleInvF reveal_Ltk_supi pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
      (by simp [reveal_Ltk_supi])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
    have hrev : ∀ acts, revOk ⟪pub "supi", σ.supi⟫ acts tr.erase := fun acts k e =>
      absurd e (pub_ne_tag (by decide) _ _)
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_Ltk_supi], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_Ltk_supi, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrev _
      · exact hrev _
    · intro o ho
      simp only [reveal_Ltk_supi, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2.2.1⟩

theorem reveal_sk_HN_ok : RuleInvF reveal_sk_HN pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [reveal_sk_HN])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : σ.idHN.Publishable tr ∧ σ.sk_HN.Publishable tr := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_sk_HN], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_sk_HN, List.mem_singleton] at ha
      subst ha
      exact fun k e => absurd e (pub_ne_tag (by decide) _ _)
    · intro o ho
      simp only [reveal_sk_HN, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2⟩

/-! ## Sequence numbers -/

theorem ue_sqn_increase_ok : RuleInvF ue_sqn_increase pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.Sqn σ.sqn_root σ.count)))
      (by simp [ue_sqn_increase])
    have h2 := hprems (Prem.linear (LFact.In σ.m)) (by simp [ue_sqn_increase])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.Sqn.Publishable tr ∧ σ.count.Publishable tr := h1
    refine ⟨by simp [eventInv_mkInstance, ue_sqn_increase, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [ue_sqn_increase]⟩⟩
    intro c hc
    simp only [ue_sqn_increase, List.mem_singleton] at hc
    subst hc
    exact ⟨app2_pub (pub_later hle h1.1) (pub_later hle h2), app2_pub (pub_later hle h1.2) (pub_later hle h2)⟩⟩

theorem hss_receive_authSync_ok : RuleInvF hss_receive_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
      (by simp [hss_receive_authSync])
    have h2 := hprems (Prem.linear (LFact.In union(σ.count, σ.dif))) (by simp [hss_receive_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h1
    have hdif := (union_args_pub h2).2
    refine ⟨by simp [eventInv_mkInstance, hss_receive_authSync, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [hss_receive_authSync]⟩⟩
    intro c hc
    simp only [hss_receive_authSync, List.mem_singleton] at hc
    subst hc
    exact ⟨app2_pub (pub_later hle h1.1) (pub_later hle hdif), pub_later hle h2⟩⟩

/-! ## The UE: attach request and synchronisation failure -/

theorem ue_send_attachReq_ok : RuleInvF ue_send_attachReq pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_send_attachReq])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.idHN σ.pk_HN))) (by simp [ue_send_attachReq])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.pk_HN.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, ue_send_attachReq, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_send_attachReq, List.mem_singleton] at hc
    subst hc
    exact ltkOk_later hle h1
  · intro o ho
    simp only [ue_send_attachReq, List.mem_singleton] at ho
    subst ho
    have h1' := ltkOk_later hle h1
    have h0 := lift3 hle (hfr 0 (by decide))
    have hR : (ue_send_attachReq.R fr).Publishable tr' := pub_label h0.1 h0.2.1
    exact pair_pub (app2_pub (pair_pub h1'.2.2.1 hR) (pub_later hle h2)) h1'.2.2.2.2⟩

theorem ue_receive_authReq_fail_freshness_send_sync_failure_ok :
    RuleInvF ue_receive_authReq_fail_freshness_send_sync_failure pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h3 := hprems (Prem.linear (LFact.In (⟪σ.RAND, ⟪xorr(σ.SqnHSS, f5(σ.k, σ.RAND)), f1(σ.k, ⟪σ.SqnHSS, σ.RAND⟫)⟫, pub "5G", σ.idSN⟫)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  have hR : σ.RAND.Publishable tr := (triple_args_pub h3).1
  refine ⟨by simp [eventInv_mkInstance, ue_receive_authReq_fail_freshness_send_sync_failure, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at hc
    subst hc
    exact ⟨pub_later hle h2.1, pub_later hle h2.2⟩
  · intro o ho
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at ho
    subst ho
    show (⟪xorr(σ.SqnUE, f5_star(σ.k, σ.RAND)), f1_star(σ.k, ⟪σ.SqnUE, σ.RAND⟫)⟫ : Bytes).Publishable tr'
    have hk := inv_later' hle h1.2.1.1
    have hR' := pub_later hle hR
    have hS := pub_later hle h2.1
    exact pair_pub (app2_pub hS (by rw [hf5s]; exact pubkdf_pub (by decide) (inv2 hk hR'.1)))
      (by rw [hf1s]; exact pubkdf_pub (by decide) (inv2 hk (pair_inv hS.1 hR'.1)))⟩

/-! ## The SEAF and the HSS: public messages -/

theorem seaf_receive_attachReq_send_air_ok : RuleInvF seaf_receive_attachReq_send_air pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.SEAF σ.idSN σ.SNID))) (by simp [seaf_receive_attachReq_send_air])
  have h2 := hprems (Prem.linear (LFact.In (⟪σ.conc_supi, σ.idHN⟫)))
    (by simp [seaf_receive_attachReq_send_air])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : σ.SNID.Publishable tr := h1
  have h2 : (⟪σ.conc_supi, σ.idHN⟫ : Bytes).Publishable tr := h2
  obtain ⟨hcs, hid⟩ := pair_args_pub h2
  refine ⟨by simp [eventInv_mkInstance, seaf_receive_attachReq_send_air, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_attachReq_send_air]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1' := lift3 hle (hfr 1 (by decide))
  have htid : (seaf_receive_attachReq_send_air.tid fr).Publishable tr' := pub_label h0.1 h0.2.1
  have hcid : (seaf_receive_attachReq_send_air.cid fr).Publishable tr' := pub_label h1'.1 h1'.2.1
  intro c hc
  simp only [seaf_receive_attachReq_send_air, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨pub_later hle h1, pub_later hle hcs, pub_later hle hid, hcid⟩
  · exact chanOk_of_pub hcid (pair_pub (pub_publishable _ _) (pair_pub (pub_later hle h2) (pub_later hle h1)))
      (fun x => pub_ne_tag (by decide) _ x)⟩

theorem seaf_receive_syncFailure_send_authSync_ok : RuleInvF seaf_receive_syncFailure_send_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.HXRES_star σ.K_seaf σ.cid))) (by simp [seaf_receive_syncFailure_send_authSync])
    have h2 := hprems (Prem.linear (LFact.In (⟪σ.SqnUEXorAKS, σ.MACS⟫)))
      (by simp [seaf_receive_syncFailure_send_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨-, -, -, hR, hcid, -, -⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧
        σ.idHN.Publishable tr ∧ σ.RAND.Publishable tr ∧ σ.cid.Publishable tr ∧ σ.K_seaf.Invariant tr ∧
        seafAia σ.idSN σ.idHN σ.RAND σ.HXRES_star σ.K_seaf tr := h1
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_syncFailure_send_authSync],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_syncFailure_send_authSync]⟩⟩
    intro c hc
    simp only [seaf_receive_syncFailure_send_authSync, List.mem_singleton] at hc
    subst hc
    exact chanOk_of_pub (pub_later hle hcid) (pub_later hle (pair_pub (pub_publishable _ _) (pair_pub hR h2)))
      (fun x => pub_ne_tag (by decide) _ x)⟩

theorem hss_receive_ac_send_aca_ok : RuleInvF hss_receive_ac_send_aca pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_HSS σ.tid σ.idHN σ.supi σ.suci σ.idSN
      (⟪pub "5G", σ.idSN⟫) σ.k σ.Sqn σ.XRES_star σ.RAND σ.sqn_root σ.sk_HN σ.cid)))
      (by simp [hss_receive_ac_send_aca])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : σ.supi.Publishable tr ∧ σ.cid.Publishable tr := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [hss_receive_ac_send_aca]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [hss_receive_ac_send_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | trivial | exact commitOk_ne1 (by decide)
    · intro c hc
      simp only [hss_receive_ac_send_aca, List.mem_singleton] at hc
      subst hc
      exact chanOk_of_pub (pub_later hle h1.2)
        (pair_pub (pub_publishable _ _) (pair_pub (pub_publishable _ _) (pub_later hle h1.1)))
        (fun x => pub_ne_tag (by decide) _ x)⟩

theorem seaf_key_confirmation_check_ok : RuleInvF seaf_key_confirmation_check pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ _
    refine ⟨?_, fun tr' _ _ _ => ⟨by simp [seaf_key_confirmation_check], by simp [seaf_key_confirmation_check]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [seaf_key_confirmation_check, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact confOk_ne1 (by decide)⟩

/-! # From `AKABindRulesG2.lean` -/

/-! ## Subscriptions and published `RES_star` -/

/-- Two subscriptions with the same key are one: the same SUPI (positions) and home network (the event
    at `p + 3` logs one `Subscribe`). -/
theorem subRel_unique {tr : ProofTrace} (htr : tr.Invariant) {s h k q s' h' q' : Bytes}
    (h1 : subRel s h k q tr.erase) (h2 : subRel s' h' k q' tr.erase) : s = s' ∧ h = h' := by
  obtain ⟨p, rfl, ek, -, hs⟩ := h1
  obtain ⟨p', rfl, ek', -, hs'⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (ek.symm.trans ek'); omega
  refine ⟨rfl, ?_⟩
  obtain ⟨ri, hri, -, ⟨-, sqn, k0, hacts⟩⟩ := act_inv htr hs
  obtain ⟨ri', hri', hm'⟩ := hs'
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false,
    reduceCtorEq] at hm'
  exact hm'.2.symm

theorem subRel_prefix {tr : ProofTrace} {j : Nat} {s h k q : Bytes} (h1 : subRel s h k q (tr.prefix j).erase) :
    subRel s h k q tr.erase :=
  subRel_later (prefix_erase_le tr j) h1

/-- **A revealed subscriber key was revealed by its SUPI and its home network.** -/
theorem krev {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hc : revOf tr.erase ⟪pub "k", k⟫) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Rev idHN ⟪pub "k", k⟫)) := by
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', hsub', hm1, hm2⟩ := hrev k rfl
  obtain ⟨rfl, rfl⟩ := subRel_unique htr hsub (subRel_prefix hsub')
  exact ⟨j, ⟨ri, hri, hm1⟩, ⟨ri, hri, hm2⟩⟩

/-- A published `RES_star` is a `RES_star`. -/
theorem resPub_shape {tr : ProofTrace} (htr : tr.Invariant) {r : Bytes} (h : resPub tr.erase r) :
    ∃ k R sn, r = resStar k R sn := by
  obtain ⟨j, a, b, hj⟩ := h
  obtain ⟨ri, hri, -, hrun⟩ := act_inv htr hj
  obtain ⟨k, R, sn, -, -, -, -, e, -⟩ := hrun r rfl
  exact ⟨k, R, sn, e⟩

/-- **A corrupt `K_seaf`** (union node `SQN`, key of the subscription of `supi` to `idHN`): `sn`'s channels
    are compromised, or the key was revealed by `supi` and `idHN`. -/
theorem kseaf_known {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn R sn S : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hS : uN S)
    (hc : ((kseafF k R sn S).label tr).IsCorrupt tr.erase) :
    scRev tr.erase sn ∨ ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Rev idHN ⟪pub "k", k⟫)) := by
  rcases kseafF_corrupt hc with h | h | h | h
  · exact .inl h
  · obtain ⟨k', R', sn', e⟩ := resPub_shape htr h
    exact absurd e.symm (resStar_ne_kseaf hS).1
  · obtain ⟨k', R', sn', e⟩ := resPub_shape htr h
    exact absurd e.symm (resStar_ne_kseaf hS).2
  · rw [hk.2.1] at h
    exact .inr (krev htr hsub h)

/-! ## The HSS sends `aia` -/

theorem hss_receive_air_send_aia_ok : RuleInvF hss_receive_air_send_aia pubL := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid σ.idSN σ.idHN
    ⟪pub "air", ⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, pub "5G", σ.idSN⟫))) (by simp [hss_receive_air_send_aia])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [hss_receive_air_send_aia])
  have h4 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
    (by simp [hss_receive_air_send_aia])
  have h5 := hprems (Prem.linear (LFact.In σ.count)) (by simp [hss_receive_air_send_aia])
  simp only [Prem.fact, stateInv_user] at h2 h3 h4
  simp only [Prem.fact, stateInv_In] at h5
  have h2 : chanOk σ.cid σ.idSN σ.idHN ⟪pub "air", ⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, pub "5G", σ.idSN⟫ tr := h2
  have h3 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h3
  have h4 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h4
  have hm : (⟪pub "air", ⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, pub "5G", σ.idSN⟫ : Bytes).Publishable tr := by
    rcases h2.2.2.2 with ⟨hm, -⟩ | ⟨R, HX, K, AU, e, -⟩
    · exact hm
    · exact absurd e (pub_ne_tag (by decide) _ _)
  have hsn : σ.idSN.Publishable tr := by
    have hm2 : (⟪⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, ⟪pub "5G", σ.idSN⟫⟫ : Bytes).Publishable tr :=
      (pair_args_pub hm).2
    exact (pair_args_pub (pair_args_pub hm2).2).2
  obtain ⟨-, -, -, -, -, -, -, -, hnS, -⟩ := hwf
  have huN : uN (union(pub "1", σ.SqnHSS)) := union_node (.pub _ (isPub_pub _)) hnS
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [hss_receive_air_send_aia]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [hss_receive_air_send_aia, mask_union, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | (intro _ e; simp only [tuple_cons_of_free pair_free, node_eq, List.cons.injEq, pub_eq_pub] at e <;> simp at e)
  have h0 := lift3 hle (hfr 0 (by decide))
  have hR : (hss_receive_air_send_aia.RAND fr).Publishable tr' := pub_label h0.1 h0.2.1
  have hk := inv_later' hle h3.2.1.1
  have hsn' := pub_later hle hsn
  have hS : (union(pub "1", σ.SqnHSS)).Publishable tr' := app2_pub (pub_publishable _ _) (pub_later hle h4.1)
  have hK : (kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(pub "1", σ.SqnHSS))).Invariant tr' :=
    kseafF_inv hk hR.1 hsn'.1 hS
  have hHX : (SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr)).Publishable
      tr' := hx_pub hk hR.1 hsn'.1
  have hsrc : srcAt tr'.erase (hss_receive_air_send_aia.RAND fr)
      (autn σ.k (hss_receive_air_send_aia.RAND fr) (union(pub "1", σ.SqnHSS))) :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, mask_union, autn])⟩
  have hAU : (autn σ.k (hss_receive_air_send_aia.RAND fr) (union(pub "1", σ.SqnHSS))).Publishable tr' := by
    refine pair_pub (app2_pub hS (f5_pub hk hR.1)) ?_
    rw [hf1]
    refine kdf_pub (by simp [isKdf]) (inv2 hk (pair_inv hS.1 hR.1)) ?_
    rw [kdfLab_f1]
    exact .inl ⟨_, _, _, rfl, hsrc⟩
  intro c hc
  simp only [hss_receive_air_send_aia, mask_union, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨pub_later hle h3.2.2.1, pub_later hle h2.1⟩
  · exact ⟨hS, app2_pub (pub_publishable _ _) (pub_later hle h4.2)⟩
  · rw [nest6]
    change chanOk σ.cid σ.idHN σ.idSN ⟪pub "aia", ⟪hss_receive_air_send_aia.RAND fr,
        SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
        kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(pub "1", σ.SqnHSS)),
        autn σ.k (hss_receive_air_send_aia.RAND fr) (union(pub "1", σ.SqnHSS))⟫⟫ tr'
    refine ⟨pub_later hle h2.1, pair_inv (pub_publishable _ _).1 (quad_inv hR.1 hHX.1 hK hAU.1), ?_, .inr ?_⟩
    · intro tr'' hle2 hsc
      have hK2 : (kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(pub "1", σ.SqnHSS))).Publishable
          tr'' := by
        show (KDF(KDF(⟪f3(σ.k, hss_receive_air_send_aia.RAND fr), f4(σ.k, hss_receive_air_send_aia.RAND fr)⟫,
          ⟪snid σ.idSN, xorr(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))⟫),
          snid σ.idSN)).Publishable tr''
        rw [hKDF (KDF(_, _))]
        refine kdf_pub (by simp [isKdf]) ?_ ?_
        · have := inv_later' hle2 hK
          rw [show kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(pub "1", σ.SqnHSS)) =
            node "KDF" _ from hKDF _ _] at this
          exact (node_Invariant_kdf role_KDF (by decide) _ _).1 this
        · rw [kdfLab_KDF]
          exact .inr ⟨_, _, rfl, hsc⟩
      exact pair_pub (pub_publishable _ _) (quad_pub (pub_later hle2 hR) (pub_later hle2 hHX) hK2
        (pub_later hle2 hAU))
    · exact ⟨_, _, _, _, rfl, hR, hHX, hAU, hK, σ.k, union(pub "1", σ.SqnHSS), σ.supi, σ.sqn_root, rfl, rfl,
        hsrc, (ltkOk_later hle h3).1, kOk_later hle h3.2.1, hS, huN⟩⟩

/-! ## The SEAF receives `aia` -/

theorem seaf_receive_aia_send_authReq_ok : RuleInvF seaf_receive_aia_send_authReq pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.cid)))
      (by simp [seaf_receive_aia_send_authReq])
    have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid σ.idHN σ.idSN
      ⟪pub "aia", σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫))) (by simp [seaf_receive_aia_send_authReq])
    simp only [Prem.fact, stateInv_user] at h1 h2
    obtain ⟨hsn, hcs, hid, hcid⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧ σ.idHN.Publishable tr ∧
        σ.cid.Publishable tr := h1
    have h2 : chanOk σ.cid σ.idHN σ.idSN ⟪pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫⟫ tr := h2
    have key : σ.RAND.Publishable tr ∧ σ.AUTN.Publishable tr ∧ σ.K_seaf.Invariant tr ∧
        seafAia σ.idSN σ.idHN σ.RAND σ.HXRES_star σ.K_seaf tr := by
      rcases h2.2.2.2 with ⟨hm, hsc⟩ | ⟨R, HX, K, AU, e, hR, -, hA, hK, hv⟩
      · obtain ⟨hR, -, hK, hA⟩ := quad_args_pub (pair_args_pub hm).2
        exact ⟨hR, hA, hK.1, .inl ⟨hsc _ rfl, hK⟩⟩
      · obtain ⟨e1, e2, e3, e4⟩ := tuple4_inj (pair_inj e).2
        subst e1 e2 e3 e4
        exact ⟨hR, hA, hK, .inr hv⟩
    obtain ⟨hR, hA, hK, hv⟩ := key
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aia_send_authReq, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact runOk_ne1 (by decide)
    · intro c hc
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at hc
      subst hc
      exact ⟨pub_later hle hsn, pub_later hle hcs, pub_later hle hid, pub_later hle hR, pub_later hle hcid,
        inv_later' hle hK, seafAia_later hle hv⟩
    · intro o ho
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at ho
      subst ho
      exact triple_pub (pub_later hle hR) (pub_later hle hA) (pub_later hle hsn)⟩

/-! ## The UE checks the MAC and publishes `RES_star` -/

theorem ue_receive_authReq_freshness_success_send_authResp_ok :
    RuleInvF ue_receive_authReq_freshness_success_send_authResp pubL := ⟨by
  intro σ hs fr tr hwf htr _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h3 := hprems (Prem.linear (LFact.In (⟪σ.RAND, ⟪xorr(f5(σ.k, σ.RAND), union(σ.SqnUE, σ.dif)),
    f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫, pub "5G", σ.idSN⟫)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  simp only [mask_union] at h3
  have h3 : (⟪σ.RAND, ⟪xorr(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)),
    f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫, snid σ.idSN⟫ : Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  obtain ⟨-, -, -, -, -, hnSqn, -, -, hndif, -⟩ := hwf
  obtain ⟨hRAND, hAM, hsnid⟩ := triple_args_pub h3
  obtain ⟨hX, hM⟩ := pair_args_pub hAM
  have hidSN := (pair_args_pub hsnid).2
  obtain ⟨hL, hU⟩ := xor_union (k := σ.k) (R := σ.RAND) hnSqn hndif
  have hUp := xorArgsU_publishable hX _ hU
  have hdif : σ.dif.Publishable tr := (union_args_pub hUp).2
  -- the MAC: an HSS logged its `Src`, or `k` was revealed
  have hcase : srcAt tr.erase σ.RAND (autn σ.k σ.RAND (union(σ.SqnUE, σ.dif))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rcases macAutn_corrupt (corrupt_of_canFlow hM.2) with h | h
    · exact .inl h
    · rw [h1.2.1.2.1] at h
      obtain ⟨j, hj, -⟩ := krev htr h1.1 h
      exact .inr ⟨j, hj⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_receive_authReq_freshness_success_send_authResp, mask_union, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · -- `Running(supi, idSN, <'SEAF','UE',<'RES_star', RES_star>>)`
      intro r hr
      obtain rfl := (pair_inj (triple_inj hr).2.2).2
      exact ⟨σ.k, σ.RAND, σ.idSN, σ.supi, σ.idHN, σ.sqn_root, union(σ.SqnUE, σ.dif), rfl, h1.1,
        by simp [ue_receive_authReq_freshness_success_send_authResp, mask_union, printed_flat, kseafF, snid], hcase⟩
    · exact runOk_ne3 (by decide)
    · exact runOk_ne3 (by decide)
    · exact runOk_ne1 (by decide)
    · exact runOk_ne1 (by decide)
    · exact True.intro
    · exact True.intro
    all_goals first
      | trivial
      | (intro _ e; simp only [tuple_cons_of_free pair_free, node_eq, List.cons.injEq, pub_eq_pub] at e <;> simp at e)
  · have hk := inv_later' hle h1.2.1.1
    have hR := pub_later hle hRAND
    intro c hc
    simp only [ue_receive_authReq_freshness_success_send_authResp, mask_union, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ltkOk_later hle h1, kseafF_inv hk hR.1 (pub_later hle hidSN).1 (pub_later hle hUp),
        σ.RAND, union(σ.SqnUE, σ.dif), rfl, hL⟩
    · exact ⟨pub_later hle hUp, app2_pub (pub_later hle h2.2) (pub_later hle hdif)⟩
  · intro o ho
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_singleton] at ho
    subst ho
    have hk := inv_later' hle h1.2.1.1
    have hR := pub_later hle hRAND
    show (resStar σ.k σ.RAND σ.idSN).Publishable tr'
    have hinv := resStar_inv hk hR.1 (pub_later hle hidSN).1
    rw [show resStar σ.k σ.RAND σ.idSN = node "KDF" _ from hKDF _ _] at hinv ⊢
    refine kdf_pub (by simp [isKdf]) ((node_Invariant_kdf role_KDF (by decide) _ _).1 hinv) ?_
    rw [kdfLab_KDF]
    refine .inl ⟨tr.length, σ.supi, σ.idSN, ?_⟩
    rw [← hKDF]
    exact actionAt_of_loggedAt hlog (by simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, snid])⟩

/-! ## The SEAF checks `RES_star` -/

theorem seaf_receive_authResp_send_ac_ok : RuleInvF seaf_receive_authResp_send_ac pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      (SHA256(σ.RES_star, σ.RAND)) σ.K_seaf σ.cid))) (by simp [seaf_receive_authResp_send_ac])
    have h2 := hprems (Prem.linear (LFact.In σ.RES_star)) (by simp [seaf_receive_authResp_send_ac])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨hsn, hcs, hid, -, hcid, hK, hv⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧
        σ.idHN.Publishable tr ∧ σ.RAND.Publishable tr ∧ σ.cid.Publishable tr ∧ σ.K_seaf.Invariant tr ∧
        seafAia σ.idSN σ.idHN σ.RAND (SHA256(σ.RES_star, σ.RAND)) σ.K_seaf tr := h1
    have hres : seafRes σ.idSN σ.idHN σ.RAND σ.RES_star σ.K_seaf tr := by
      rcases hv with h | ⟨k, S, supi, sqn, eK, eHX, hsrc, hsub, hk, -, huN⟩
      · exact .inl h
      · rw [hSHA, hSHA] at eHX
        have e := (node_inj eHX).2
        simp only [List.cons.injEq, and_true] at e
        exact .inr ⟨k, S, supi, sqn, eK, e, hsrc, hsub, hk, huN⟩
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_authResp_send_ac]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_authResp_send_ac, List.mem_singleton] at ha
      subst ha
      exact runOk_ne1 (by decide)
    · intro c hc
      simp only [seaf_receive_authResp_send_ac, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨inv_later' hle hK, pub_later hle h2, seafRes_later hle hres⟩
      · exact chanOk_of_pub (pub_later hle hcid) (pub_later hle (pair_pub (pub_publishable _ _)
          (triple_pub h2 (pair_pub hcs hid) hsn))) (fun x => pub_ne_tag (by decide) _ x)⟩

/-! ## The SEAF commits -/

theorem seaf_receive_aca_ok : RuleInvF seaf_receive_aca pubL := ⟨by
  intro σ hs fr tr _ htr _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SEAF σ.tid σ.idSN (⟪pub "5G", σ.idSN⟫)
    σ.conc_supi σ.idHN σ.RAND σ.RES_star σ.K_seaf σ.cid))) (by simp [seaf_receive_aca])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hK, hRES, hres⟩ : σ.K_seaf.Invariant tr ∧ σ.RES_star.Publishable tr ∧
      seafRes σ.idSN σ.idHN σ.RAND σ.RES_star σ.K_seaf tr := h1
  -- the commit's agreement: the `RES_star` of the HSS session is a UE's, or its key was revealed
  have hcl : scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase ∨
      kRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase ∨
      ∃ k R Sq S supiU idHNU sqn j, σ.K_seaf = kseafF k R σ.idSN Sq ∧ srcAt tr.erase R (autn k R Sq) ∧
        subRel supiU idHNU k sqn tr.erase ∧
        ActionAt tr.erase j (LAction.user (Action.Running supiU σ.idSN
          ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", kseafF k R σ.idSN S⟫⟫)) ∧
        (srcAt tr.erase R (autn k R S) ∨
          ∃ j', ActionAt tr.erase j' (LAction.user (Action.Rev supiU ⟪pub "k", k⟫))) := by
    rcases hres with ⟨hsc, -⟩ | ⟨k, Sq, supi, sqn, eK, eRES, hsrc, hsub, hk, -⟩
    · exact .inl ⟨σ.idHN, hsc, by simp [honestIn, seaf_receive_aca]⟩
    · have hc := corrupt_of_canFlow hRES.2
      rw [eRES] at hc
      rcases resStar_corrupt hc with hp | hkc
      · obtain ⟨j, a', b', hj⟩ := hp
        obtain ⟨ri, hri, -, hrun⟩ := act_inv htr hj
        obtain ⟨k', R', sn', supiU, idHNU, sqnU, S, er, hsubU, hmem, hsrcU⟩ := hrun _ rfl
        obtain ⟨rfl, rfl, rfl⟩ := resStar_inj er
        refine .inr (.inr ⟨k, σ.RAND, Sq, S, supiU, idHNU, sqnU, j, eK, hsrc, subRel_prefix hsubU,
          ⟨ri, hri, hmem⟩, ?_⟩)
        rcases hsrcU with h | ⟨j', hj'⟩
        · exact .inl (srcAt_later (prefix_erase_le tr j) h)
        · exact .inr ⟨j', actionAt_later (prefix_erase_le tr j) hj'⟩
      · rw [hk.2.1] at hkc
        obtain ⟨j, -, hj⟩ := krev htr hsub hkc
        exact .inr (.inl ⟨σ.idHN, k, j, hj, by simp [honestIn, seaf_receive_aca]⟩)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [seaf_receive_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact runOk_ne1 (by decide)
    · exact runOk_ne1 (by decide)
    · exact runOk_ne1 (by decide)
    · exact True.intro
    · exact commitOk_ne2 (by decide)
    · exact commitOk_ne2 (by decide)
    · exact commitOk_ne2 (by decide)
    · -- `Commit(idSN, supi, <'SEAF','UE',<'K_seaf', K_seaf>>)`
      intro x hx
      obtain rfl := (pair_inj (triple_inj hx).2.2).2
      exact hcl
    · exact commitOk_ne3 (by decide)
    · exact commitOk_ne3 (by decide)
    · exact True.intro
    · exact True.intro
    · exact True.intro
  · intro c hc
    simp only [seaf_receive_aca, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [seaf_receive_aca, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    refine kdf_pub (by simp [isKdf]) (inv2 (inv_later' hle hK) (pub_publishable _ _).1) ?_
    rw [kdfLab_f1]
    exact .inr (.inl ⟨_, rfl, tr.length, σ.idSN, σ.supi,
      actionAt_of_loggedAt hlog (by simp [seaf_receive_aca, printed_flat])⟩)⟩

/-! ## The UE confirms the key -/

theorem ue_key_confirmation_ok : RuleInvF ue_key_confirmation pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root σ.idSN σ.K_seaf)))
    (by simp [ue_key_confirmation])
  have h2 := hprems (Prem.linear (LFact.In f1(σ.K_seaf, pub "SEAF"))) (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  obtain ⟨hltk, hK, R, S, eK, huN⟩ : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr ∧ σ.K_seaf.Invariant tr ∧
      ∃ R S, σ.K_seaf = kseafF σ.k R σ.idSN S ∧ uN S := h1
  have h2 : (f1(σ.K_seaf, pub "SEAF")).Publishable tr := h2
  -- the MAC `f1(K_seaf, 'SEAF')`: a SEAF ran on `K_seaf`, or `K_seaf` is corrupt
  have hcl : scRevH ((ue_key_confirmation.actions σ fr).map LAction.user) tr.erase ∨
      kRevH ((ue_key_confirmation.actions σ fr).map LAction.user) tr.erase ∨ seafRun tr.erase σ.K_seaf := by
    rcases macSeaf_corrupt (corrupt_of_canFlow h2.2) with h | h
    · exact .inr (.inr h)
    · rw [eK] at h
      rcases kseaf_known htr hltk.1 hltk.2.1 huN h with hsc | ⟨j, hj, -⟩
      · exact .inl ⟨σ.idSN, hsc, by simp [honestIn, ue_key_confirmation]⟩
      · exact .inr (.inl ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [ue_key_confirmation], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_key_confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact confOk_ne2 (by decide) | exact confOk_ne3 (by decide) | skip
    -- `CommitConf(supi, idSN, <'UE','SEAF',<'K_seaf', K_seaf>>)`
    intro x hx
    obtain rfl := (pair_inj (triple_inj hx).2.2).2
    exact ⟨⟨σ.k, R, S, σ.idHN, σ.sqn_root, eK, hltk.1, hltk.2.1, huN, by simp [honestIn, ue_key_confirmation]⟩,
      by simp [honestIn, ue_key_confirmation], by simp [honestIn, ue_key_confirmation], hcl⟩
  · intro o ho
    simp only [ue_key_confirmation, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    refine kdf_pub (by simp [isKdf]) (inv2 (inv_later' hle hK) (pub_publishable _ _).1) ?_
    rw [kdfLab_f1]
    exact .inr (.inr ⟨_, rfl⟩)⟩

/-! # From `AKABindInv.lean` -/

/-- Every rule keeps the invariant. -/
theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_secure_ok⟩
  · exact ⟨_, receive_secure_ok⟩
  · exact ⟨_, secureChannel_compromised_in_ok⟩
  · exact ⟨_, secureChannel_compromised_out_ok⟩
  · exact ⟨_, init_servNet_ok⟩
  · exact ⟨_, init_homeNet_ok⟩
  · exact ⟨_, add_subscription_ok⟩
  · exact ⟨_, reveal_Ltk_Sym_ok⟩
  · exact ⟨_, reveal_Ltk_Sqn_ok⟩
  · exact ⟨_, reveal_Ltk_supi_ok⟩
  · exact ⟨_, reveal_sk_HN_ok⟩
  · exact ⟨_, ue_sqn_increase_ok⟩
  · exact ⟨_, ue_send_attachReq_ok⟩
  · exact ⟨_, seaf_receive_attachReq_send_air_ok⟩
  · exact ⟨_, hss_receive_air_send_aia_ok⟩
  · exact ⟨_, seaf_receive_aia_send_authReq_ok⟩
  · exact ⟨_, ue_receive_authReq_freshness_success_send_authResp_ok⟩
  · exact ⟨_, ue_receive_authReq_fail_freshness_send_sync_failure_ok⟩
  · exact ⟨_, seaf_receive_authResp_send_ac_ok⟩
  · exact ⟨_, seaf_receive_syncFailure_send_authSync_ok⟩
  · exact ⟨_, hss_receive_ac_send_aca_ok⟩
  · exact ⟨_, seaf_receive_aca_ok⟩
  · exact ⟨_, hss_receive_authSync_ok⟩
  · exact ⟨_, ue_key_confirmation_ok⟩
  · exact ⟨_, seaf_key_confirmation_check_ok⟩

/-! # From `AKABindOrigin.lean` -/

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

namespace Orig

set_option hygiene false in
/-- The steps behind an action `h ∈ r.actions …` of a step `hstep`: one goal per rule that logs it. -/
macro "bb_act_origin" h:ident : tactic => `(tactic|
  (rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_servNet, init_homeNet, add_subscription, reveal_Ltk_Sym, reveal_Ltk_Sqn, reveal_Ltk_supi, reveal_sk_HN, ue_sqn_increase, ue_send_attachReq, seaf_receive_attachReq_send_air, hss_receive_air_send_aia, seaf_receive_aia_send_authReq, ue_receive_authReq_freshness_success_send_authResp, ue_receive_authReq_fail_freshness_send_sync_failure, seaf_receive_authResp_send_ac, seaf_receive_syncFailure_send_authSync, hss_receive_ac_send_aca, seaf_receive_aca, hss_receive_authSync, ue_key_confirmation, seaf_key_confirmation_check] at $h:ident))

theorem node_eq' {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem tup1 (x : Bytes) : tuple sig [x] = x := rfl

/-- Refute (or decompose) equations between tagged tuples. -/
macro "bb_tag_simp" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons_of_free pair_free, tup1, node_eq', List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

/-- The secure channel from the `SndS` at `u` to the `RcvS` at `w`: the `send_secure` step that consumes the
    `SndS`, and the `receive_secure` step that consumes its `Sec`. -/
def RcvChain (es : List (Entry Fact Action)) (u w : Nat) : Prop :=
  ∃ (p4 : List (Entry Fact Action)) (σ4 : send_secure.Vars) (p3 : List (Entry Fact Action))
    (σ3 : receive_secure.Vars),
    StepAt rules es p4 send_secure σ4 [u] ∧
    StepAt rules es p3 receive_secure σ3 [p4.length + send_secure.nFresh + 1 + 0] ∧
    w = p3.length + receive_secure.nFresh + 1 + 0

/-- The SEAF's steps from a received `aia` to its commit: the `seaf_receive_aia_send_authReq` step that consumes
    the `RcvS` at `w`, the `seaf_receive_authResp_send_ac` step that consumes its `St_2_SEAF`, and the
    `seaf_receive_aca` step at `i` that consumes that step's `St_3_SEAF`. -/
def AcaChain (es : List (Entry Fact Action)) (i w : Nat) : Prop :=
  ∃ (p2 : List (Entry Fact Action)) (σ2 : seaf_receive_aia_send_authReq.Vars) (u0 : Nat)
    (p1 : List (Entry Fact Action)) (σ1 : seaf_receive_authResp_send_ac.Vars) (v1 : Nat)
    (p0 : List (Entry Fact Action)) (σ0 : seaf_receive_aca.Vars) (x1 : Nat),
    StepAt rules es p2 seaf_receive_aia_send_authReq σ2 [u0, w] ∧
    StepAt rules es p1 seaf_receive_authResp_send_ac σ1
      [p2.length + seaf_receive_aia_send_authReq.nFresh + 1 + 0, v1] ∧
    StepAt rules es p0 seaf_receive_aca σ0 [p1.length + seaf_receive_authResp_send_ac.nFresh + 1 + 0, x1] ∧
    i = p0.length + seaf_receive_aca.nFresh

section Uniq

variable (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
  (hl : LinearE es)
include hd hes hl

/-- **One `Src` per `RAND`**: `Src(RAND, AUTN)` is logged by the HSS's step that generated `RAND`. -/
theorem src_unique {j1 j2 : Nat} {R AU1 AU2 : Bytes}
    (h1 : ActionAt (build es) j1 (.user (Action.Src R AU1)))
    (h2 : ActionAt (build es) j2 (.user (Action.Src R AU2))) : AU1 = AU2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es j1 _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  bb_act_origin hact
  obtain ⟨rfl, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es j2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  bb_act_origin hact'
  obtain ⟨e1, rfl⟩ := hact'
  have hp := hss_receive_air_send_aia.unique_RAND hes hl hstep1 hstep e1
  have hi := hstep1.inst_eq hstep hp
  rw [← hi] at hmem'
  simp [Rule.instAt, mkInstance, hss_receive_air_send_aia] at hmem'
  exact hmem'.symm

omit hd hes in
/-- A channel from one `SndS` ends in one `RcvS`. -/
theorem rcv_down {u w w' : Nat} (h1 : RcvChain es u w) (h2 : RcvChain es u w') : w = w' := by
  obtain ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩ := h1
  obtain ⟨q4, τ4, q3, τ3, t4, t3, rfl⟩ := h2
  have e4 := s4.same_of_linear hl t4 (k := 0) (u := u)
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
  have e3 := s3.same_of_linear hl t3 (k := 0) (u := p4.length + send_secure.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
    (by rw [e4]; simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
  omega

omit hd hes in
/-- A `RcvS` is consumed by one SEAF chain. -/
theorem aca_down {i i2 w : Nat} (h1 : AcaChain es i w) (h2 : AcaChain es i2 w) : i = i2 := by
  obtain ⟨p2, σ2, u0, p1, σ1, v1, p0, σ0, x1, s2, s1, s0, rfl⟩ := h1
  obtain ⟨q2, τ2, u0', q1, τ1, v1', q0, τ0, x1', t2, t1, t0, rfl⟩ := h2
  have e2 := s2.same_of_linear hl t2 (k := 1) (u := w)
    (by simp [Rule.instAt, mkInstance, seaf_receive_aia_send_authReq, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, seaf_receive_aia_send_authReq, Prem.isLinear])
  have e1 := s1.same_of_linear hl t1 (k := 0) (u := p2.length + seaf_receive_aia_send_authReq.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, seaf_receive_authResp_send_ac, Prem.isLinear])
    (by rw [e2]; simp [Rule.instAt, mkInstance, seaf_receive_authResp_send_ac, Prem.isLinear])
  have e0 := s0.same_of_linear hl t0 (k := 0) (u := p1.length + seaf_receive_authResp_send_ac.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, seaf_receive_aca, Prem.isLinear])
    (by rw [e1]; simp [Rule.instAt, mkInstance, seaf_receive_aca, Prem.isLinear])
  omega

omit hd hl in
/-- **Where a received message comes from**: the `SndS` of an honest sender through the secure channel, or
    the attacker injected it (logging the compromise of the claimed sender's channels and `Injected`). -/
theorem rcv_origin {w : Nat} {cid A B m : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    (∃ u, RcvChain es u w ∧ es[u]? = some (.st (.user (Fact.SndS cid A B m)))) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected m) ∈ ri.actions) := by
  obtain ⟨p3, σ3, hs3, s3, rfl, e0, e1, e2, e3⟩ := origin_RcvS hes hw
  have hln3 : hs3.length = 1 := by have := s3.checks.1; simpa [receive_secure] using this
  match hs3, hln3, s3 with
  | [x0], _, s3 =>
    obtain ⟨-, hx⟩ := s3.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hx
    rw [e0, e1, e2, e3] at hx
    rcases origin_Sec hes hx with ⟨p4, σ4, hs4, s4, rfl, f0, f1, f2, f3⟩ | ⟨p5, σ5, hs5, s5, rfl, f0, f1, f2, f3⟩
    · have hln4 : hs4.length = 1 := by have := s4.checks.1; simpa [send_secure] using this
      match hs4, hln4, s4 with
      | [y0], _, s4 =>
        obtain ⟨-, hy⟩ := s4.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
        simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hy
        rw [f0, f1, f2, f3] at hy
        exact .inl ⟨y0, ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩, hy⟩
    · right
      refine ⟨p5.length + secureChannel_compromised_in.nFresh, _, s5.event, ?_, ?_⟩
      · rw [← f1]; simp [Rule.instAt, mkInstance, secureChannel_compromised_in]
      · rw [← f3]; simp [Rule.instAt, mkInstance, secureChannel_compromised_in]

omit hd hl in
/-- **Where an `aia` that a SEAF received comes from**: the `SndS` of an HSS step, whose `K_seaf` it carries
    and whose channel identifier and parties it names, through the secure channel, or the attacker injected it. -/
theorem aia_origin {w : Nat} {cid A B R HX K AU : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "aia", ⟪R, HX, K, AU⟫⟫)))) :
    (∃ (p6 : List (Entry Fact Action)) (σ6 : hss_receive_air_send_aia.Vars) (hs6 : List Nat),
      StepAt rules es p6 hss_receive_air_send_aia σ6 hs6 ∧
      K = kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
        σ6.idSN (union(pub "1", σ6.SqnHSS)) ∧
      σ6.cid = cid ∧ σ6.idHN = A ∧ σ6.idSN = B ∧
      RcvChain es (p6.length + hss_receive_air_send_aia.nFresh + 1 + 2) w) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) ∈ ri.actions) := by
  rcases rcv_origin hes hw with ⟨u, hc, hu⟩ | h
  · rcases origin_SndS hes hu with ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ | ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ |
        ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ | ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ |
        ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩
    all_goals first
      | (exfalso; bb_tag_simp e; done)
      | (left
         refine ⟨p6, σ6, hs6, s6, ?_, e0, e1, e2, hc⟩
         bb_tag_simp e
         rw [mask_union] at e
         exact e.2.2.1.symm)
  · exact .inr h

omit hd hl in
/-- **Where an `aca` that a SEAF received comes from**: an HSS session (its `aia` step) with that channel
    identifier, parties and SUPI, or the attacker injected it. -/
theorem aca_origin {w : Nat} {cid A B s : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "aca", ⟪pub "confirm", s⟫⟫)))) :
    (∃ (p8 : List (Entry Fact Action)) (σ8 : hss_receive_air_send_aia.Vars) (hs8 : List Nat),
      StepAt rules es p8 hss_receive_air_send_aia σ8 hs8 ∧ σ8.cid = cid ∧ σ8.idHN = A ∧ σ8.idSN = B ∧
        σ8.supi = s) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions) := by
  rcases rcv_origin hes hw with ⟨u, -, hu⟩ | ⟨q, ri, hq, hm, -⟩
  · rcases origin_SndS hes hu with ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ | ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ |
        ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ | ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ |
        ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩
    all_goals first
      | (exfalso; bb_tag_simp e; done)
      | skip
    bb_tag_simp e
    obtain ⟨u', -, hu'⟩ := hss_receive_ac_send_aca.premAt_0 s7
    obtain ⟨p8, σ8, hs8, s8, rfl, -, f1, f2, -, f4, -, -, -, -, -, -, -, f12⟩ := origin_St_1_HSS hes hu'
    left
    refine ⟨p8, σ8, hs8, s8, f12.trans e0, f1.trans e1, f4.trans e2, f2.trans ?_⟩
    exact e
  · exact .inr ⟨q, ri, hq, hm⟩

omit hd in
/-- **Two HSS sessions on one channel identifier, for one serving network, are one**, unless the serving
    network's channels are compromised: both received an `air` on `cid`, which only the SEAF's step that
    generated `cid` sends (or the attacker injects); its `SndS` reaches one `RcvS`. -/
theorem air_same {p6 p8 : List (Entry Fact Action)} {σ6 σ8 : hss_receive_air_send_aia.Vars} {hs6 hs8 : List Nat}
    (s6 : StepAt rules es p6 hss_receive_air_send_aia σ6 hs6) (s8 : StepAt rules es p8 hss_receive_air_send_aia σ8 hs8)
    (ec : σ6.cid = σ8.cid) (esn : σ6.idSN = σ8.idSN) (_ehn : σ6.idHN = σ8.idHN) :
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev σ6.idSN (pub "secureChannel")) ∈ ri.actions) ∨ p6.length = p8.length := by
  have hln6 : hs6.length = 5 := by have := s6.checks.1; simpa [hss_receive_air_send_aia] using this
  have hln8 : hs8.length = 5 := by have := s8.checks.1; simpa [hss_receive_air_send_aia] using this
  match hs6, hln6, s6, hs8, hln8, s8 with
  | [a0, a1, a2, a3, a4], _, s6, [b0, b1, b2, b3, b4], _, s8 =>
    obtain ⟨-, ha⟩ := s6.prem _ (List.getElem_mem (n := 1) (by simp [hss_receive_air_send_aia]))
    obtain ⟨-, hb⟩ := s8.prem _ (List.getElem_mem (n := 1) (by simp [hss_receive_air_send_aia]))
    simp only [hss_receive_air_send_aia, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at ha hb
    rcases rcv_origin hes ha with ⟨u6, c6, hu6⟩ | ⟨q, ri, hq, hm, -⟩
    · rcases rcv_origin hes hb with ⟨u8, c8, hu8⟩ | ⟨q, ri, hq, hm, -⟩
      · -- both `air` from the SEAF's step that generated `cid`
        have src : ∀ {u : Nat} {c A B m : Bytes}, es[u]? = some (.st (.user (Fact.SndS c A B ⟪pub "air", m⟫))) →
            ∃ (p9 : List (Entry Fact Action)) (σ9 : seaf_receive_attachReq_send_air.Vars) (hs9 : List Nat),
              StepAt rules es p9 seaf_receive_attachReq_send_air σ9 hs9 ∧
              u = p9.length + seaf_receive_attachReq_send_air.nFresh + 1 + 1 ∧
              seaf_receive_attachReq_send_air.cid (freshVec p9.length seaf_receive_attachReq_send_air.nFresh) = c := by
          intro u c A B m hu
          rcases origin_SndS hes hu with ⟨p9, σ9, hs9, s9, rfl, e0, -, -, -⟩ | ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩ |
              ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩ | ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩ |
              ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩
          · exact ⟨p9, σ9, hs9, s9, rfl, e0⟩
          all_goals (exfalso; bb_tag_simp e)
        obtain ⟨p9, σ9, hs9, s9, rfl, e9⟩ := src hu6
        obtain ⟨p9', σ9', hs9', s9', hu8', e9'⟩ := src hu8
        have hp := seaf_receive_attachReq_send_air.unique_cid hes hl s9 s9' (e9.trans (ec.trans e9'.symm))
        rw [← hp] at hu8'
        subst hu8'
        have hw := rcv_down hl c6 c8
        subst hw
        right
        exact s6.same_of_linear hl s8 (k := 0) (u := a1)
          (by simp [Rule.instAt, mkInstance, hss_receive_air_send_aia, Prem.isLinear])
          (by simp [Rule.instAt, mkInstance, hss_receive_air_send_aia, Prem.isLinear])
      · left
        exact ⟨q, ri, hq, by rw [esn]; exact hm⟩
    · exact .inl ⟨q, ri, hq, hm⟩

omit hd in
/-- **The binding channel**: the `K_seaf` that the SEAF of a `seaf_receive_aca` step received was injected
    (`idHN`'s channels compromised), or it is an HSS session's (for that serving network and home network,
    whose key is a subscription's), and the SUPI that the step received in `aca` is that session's SUPI, unless
    the channels of `idHN` or `idSN` are compromised. -/
theorem aca_bind {pre0 : List (Entry Fact Action)} {σ0 : seaf_receive_aca.Vars} {hs0 : List Nat}
    (hstep : StepAt rules es pre0 seaf_receive_aca σ0 hs0) :
    (∃ (q : Nat) (ri : RuleInstance Action) (R HX AU : Bytes), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev σ0.idHN (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, σ0.K_seaf, AU⟫⟫) ∈ ri.actions) ∨
    ∃ (p6 : List (Entry Fact Action)) (σ6 : hss_receive_air_send_aia.Vars) (hs6 : List Nat),
      StepAt rules es p6 hss_receive_air_send_aia σ6 hs6 ∧
      σ0.K_seaf = kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
        σ6.idSN (union(pub "1", σ6.SqnHSS)) ∧
      σ6.idHN = σ0.idHN ∧ σ6.idSN = σ0.idSN ∧
      (∃ u : Nat, es[u]? = some (Entry.st (LFact.user (Fact.Ltk_Sym σ6.supi σ6.idHN σ6.k σ6.sqn_root)))) ∧
      ((∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
          LAction.user (Action.Rev σ0.idHN (pub "secureChannel")) ∈ ri.actions) ∨
        (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
          LAction.user (Action.Rev σ0.idSN (pub "secureChannel")) ∈ ri.actions) ∨
        σ6.supi = σ0.supi) := by
  have hln : hs0.length = 2 := by have := hstep.checks.1; simpa [seaf_receive_aca] using this
  match hs0, hln, hstep with
  | [x0, x1], _, h0 =>
    obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_aca]))
    obtain ⟨-, hv⟩ := h0.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aca]))
    simp only [seaf_receive_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hu hv
    obtain ⟨p1, σ1, hs1, s1, rfl, -, e1, -, -, e4, -, -, e7, e8⟩ := origin_St_3_SEAF hes hu
    have hln1 : hs1.length = 2 := by have := s1.checks.1; simpa [seaf_receive_authResp_send_ac] using this
    match hs1, hln1, s1 with
    | [y0, y1], _, s1 =>
      obtain ⟨-, hy⟩ := s1.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_authResp_send_ac]))
      simp only [seaf_receive_authResp_send_ac, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hy
      obtain ⟨p2, σ2, hs2, s2, rfl, -, f1, -, -, f4, -, -, f7, f8⟩ := origin_St_2_SEAF hes hy
      have hln2 : hs2.length = 2 := by have := s2.checks.1; simpa [seaf_receive_aia_send_authReq] using this
      match hs2, hln2, s2 with
      | [z0, z1], _, s2 =>
        obtain ⟨-, hz⟩ := s2.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aia_send_authReq]))
        simp only [seaf_receive_aia_send_authReq, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hz
        have eHN : σ2.idHN = σ0.idHN := f4.trans e4
        have eSN : σ2.idSN = σ0.idSN := f1.trans e1
        have eK : σ2.K_seaf = σ0.K_seaf := f7.trans e7
        have eC : σ2.cid = σ0.cid := f8.trans e8
        rcases aia_origin hes hz with ⟨p6, σ6, hs6, s6, hK6, c6, hn6, sn6, -⟩ | ⟨q, ri, hq, hm1, hm2⟩
        · right
          obtain ⟨u, -, hu6⟩ := hss_receive_air_send_aia.premAt_2 s6
          refine ⟨p6, σ6, hs6, s6, eK ▸ hK6, hn6.trans eHN, sn6.trans eSN, ⟨u, hu6⟩, ?_⟩
          rcases aca_origin hes hv with ⟨p8, σ8, hs8, s8, c8, hn8, sn8, su8⟩ | ⟨q, ri, hq, hm⟩
          · rcases air_same hes hl s6 s8 ((c6.trans eC).trans c8.symm) ((sn6.trans eSN).trans sn8.symm)
                ((hn6.trans eHN).trans hn8.symm) with ⟨q, ri, hq, hm⟩ | hp
            · exact .inr (.inl ⟨q, ri, hq, by rw [← sn6.trans eSN]; exact hm⟩)
            · have hc := s6.conc_eq s8 hp 0 (by simp [hss_receive_air_send_aia]) (by simp [hss_receive_air_send_aia])
              simp only [hss_receive_air_send_aia, List.getElem_cons_zero, Fact.St_1_HSS.injEq] at hc
              exact .inr (.inr (hc.2.2.1.trans su8))
          · exact .inl ⟨q, ri, hq, hm⟩
        · left
          refine ⟨q, ri, σ2.RAND, σ2.HXRES_star, σ2.AUTN, hq, by rw [← eHN]; exact hm1, ?_⟩
          rw [← eK]; exact hm2

omit hl in
/-- **The SEAF's commit on `K_seaf` with the UE**, back to the `aia` it received: its chain consumed a `RcvS`
    of an `aia` with that `K_seaf`. -/
theorem aca_up {i : Nat} {a b t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫))) :
    ∃ w cid A B R HX AU, AcaChain es i w ∧
      es[w]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "aia", ⟪R, HX, t, AU⟫⟫))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  bb_act_origin hact <;> bb_tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [seaf_receive_aca] using this
  match hs, hln, hstep with
  | [x0, x1], _, h0 =>
    obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_aca]))
    simp only [seaf_receive_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    obtain ⟨p1, σ1, hs1, s1, rfl, -, -, -, -, -, -, -, eK1, -⟩ := origin_St_3_SEAF hes hu
    have hln1 : hs1.length = 2 := by have := s1.checks.1; simpa [seaf_receive_authResp_send_ac] using this
    match hs1, hln1, s1 with
    | [y0, y1], _, s1 =>
      obtain ⟨-, hv⟩ := s1.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_authResp_send_ac]))
      simp only [seaf_receive_authResp_send_ac, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hv
      obtain ⟨p2, σ2, hs2, s2, rfl, -, -, -, -, -, -, -, eK2, -⟩ := origin_St_2_SEAF hes hv
      have hln2 : hs2.length = 2 := by have := s2.checks.1; simpa [seaf_receive_aia_send_authReq] using this
      match hs2, hln2, s2 with
      | [z0, z1], _, s2 =>
        obtain ⟨-, hw⟩ := s2.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aia_send_authReq]))
        simp only [seaf_receive_aia_send_authReq, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hw
        refine ⟨z1, σ2.cid, σ2.idHN, σ2.idSN, σ2.RAND, σ2.HXRES_star, σ2.AUTN,
          ⟨p2, σ2, z0, p1, σ1, y1, pre, σ, x1, s2, s1, h0, rfl⟩, ?_⟩
        rw [hw, ← eK1, ← eK2]
        rfl

/-- **The SEAF's commits on one `K_seaf` with the UE are one step**, or the attacker injected an `aia` with
    that `K_seaf`: both chains come from HSS steps with the `RAND` of `K_seaf`, which is one step, whose
    `SndS` reaches one `RcvS` and one commit. -/
theorem seaf_kseaf_unique {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 ∨ ∃ (q : Nat) (ri : RuleInstance Action) (A R HX AU : Bytes), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫) ∈ ri.actions := by
  obtain ⟨w1, c1, A1, B1, R1, HX1, AU1, ch1, hw1⟩ := aca_up hd hes h1
  obtain ⟨w2, c2, A2, B2, R2, HX2, AU2, ch2, hw2⟩ := aca_up hd hes h2
  rcases aia_origin hes hw1 with ⟨p6, σ6, hs6, s6, et1, -, -, -, r1⟩ | ⟨q, ri, hq, hm, hm'⟩
  · rcases aia_origin hes hw2 with ⟨p7, σ7, hs7, s7, et2, -, -, -, r2⟩ | ⟨q, ri, hq, hm, hm'⟩
    · have e : kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
            σ6.idSN (union(pub "1", σ6.SqnHSS)) =
          kseafF σ7.k (hss_receive_air_send_aia.RAND (freshVec p7.length hss_receive_air_send_aia.nFresh))
            σ7.idSN (union(pub "1", σ7.SqnHSS)) :=
        et1.symm.trans et2
      obtain ⟨-, eR, -, -⟩ := kseafF_inj e
      have hp := hss_receive_air_send_aia.unique_RAND hes hl s6 s7 eR
      rw [hp] at r1
      exact .inl (aca_down hl ch1 (rcv_down hl r1 r2 ▸ ch2))
    · exact .inr ⟨q, ri, A2, R2, HX2, AU2, hq, hm, hm'⟩
  · exact .inr ⟨q, ri, A1, R1, HX1, AU1, hq, hm, hm'⟩

end Uniq

end Orig

/-! ## From the invariant and the origins to the lemmas -/

section Final

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
/-- An action logged in a prefix of the trace is logged in the trace. -/
theorem act_full {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : ActionAt trP.erase j a := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).2

omit hinv in
/-- An action logged in a prefix of the trace is logged before its end. -/
theorem act_lt {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : j < i := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).1

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {es : List (Entry Fact Action)} (hes : trP.erase = build es) {k : Nat} {f : Fact}
    (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

omit hinv in
/-- A value publishable on a prefix of the trace has a corrupt label on the trace. -/
theorem corrupt_of_pub {q : Nat} {x : Bytes} (h : x.Publishable (trP.prefix q)) :
    (x.label trP).IsCorrupt trP.erase := by
  have hc := corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP q)) h.2)
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ h.1)] at hc

/-- An `aia` injected with `K` makes `K` publishable then. -/
theorem injected_key {q : Nat} {R HX K AU : Bytes}
    (h : ActionAt trP.erase q (LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, K, AU⟫⟫))) :
    (K.label trP).IsCorrupt trP.erase := by
  obtain ⟨_, -, -, hpub0⟩ := act_inv hinv h
  have hpub : (⟪pub "aia", ⟪R, HX, K, AU⟫⟫ : Bytes).Publishable (trP.prefix q) := hpub0
  exact corrupt_of_pub (quad_args_pub (pair_args_pub hpub).2).2.2.1

/-- **One UE key confirmation per `K_seaf`**: `K_seaf` names the key (so the subscription) and the sequence
    number that the UE's step used (`sqn_ue_unique`), whose `St_2_UE` one confirmation consumes. -/
theorem ue_conf_unique (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hl : LinearE es) (hes_eq : trP.erase = build es)
    (huniq : ∀ (supi HN Sqn : Bytes) (i j : Nat), ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN Sqn)) ∧
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN Sqn)) → i = j)
    {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  -- the UE step behind a confirmation: its `St_2_UE`, the step that stored it, and its subscription
  have up : ∀ {i : Nat} {a b : Bytes},
      ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)) →
      ∃ (pre : List (Entry Fact Action)) (σ : ue_key_confirmation.Vars) (x0 x1 : Nat)
        (pρ : List (Entry Fact Action)) (ρ : ue_receive_authReq_freshness_success_send_authResp.Vars)
        (hsρ : List Nat),
        StepAt rules es pre ue_key_confirmation σ [x0, x1] ∧ i = pre.length + ue_key_confirmation.nFresh ∧
        StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ ∧
        x0 = pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∧
        t = kseafF ρ.k ρ.RAND ρ.idSN (union(ρ.SqnUE, ρ.dif)) ∧
        subRel ρ.supi ρ.idHN ρ.k ρ.sqn_root trP.erase := by
    intro i a b h
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    bb_act_origin hact <;> bb_tag_simp hact
    obtain ⟨-, -, rfl⟩ := hact
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [ue_key_confirmation] using this
    match hs, hln, hstep with
    | [x0, x1], _, h0 =>
      obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [ue_key_confirmation]))
      simp only [ue_key_confirmation, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
      obtain ⟨pρ, ρ, hsρ, sρ, rfl, -, -, -, -, -, -, eK⟩ := origin_St_2_UE hes hu
      obtain ⟨u, -, hu1⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_0 sρ
      have hltk : ltkOk ρ.supi ρ.idHN ρ.k ρ.sqn_root trP := stored_es hinv hes_eq hu1
      rw [mask_union] at eK
      exact ⟨pre, σ, _, x1, pρ, ρ, hsρ, h0, rfl, sρ, rfl, eK.symm, hltk.1⟩
  obtain ⟨pre, σ, x0, x1, pρ, ρ, hsρ, s0, rfl, sρ, rfl, et, hsub⟩ := up h1
  obtain ⟨pre', σ', x0', x1', pρ', ρ', hsρ', s0', rfl, sρ', rfl, et', hsub'⟩ := up h2
  have hn := sρ.wf
  have hn' := sρ'.wf
  simp only [ue_receive_authReq_freshness_success_send_authResp] at hn hn'
  obtain ⟨-, -, -, -, -, hn1, -, -, hn2, -⟩ := hn
  obtain ⟨-, -, -, -, -, hn1', -, -, hn2', -⟩ := hn'
  obtain ⟨ek, -, -, eS⟩ := kseafF_inj' (union_node hn1 hn2) (union_node hn1' hn2') (et.symm.trans et')
  rw [← ek] at hsub'
  obtain ⟨es1, es2⟩ := subRel_unique hinv hsub hsub'
  have use : ∀ {pρ : List (Entry Fact Action)} {ρ : ue_receive_authReq_freshness_success_send_authResp.Vars}
      {hsρ : List Nat}, StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ →
      ActionAt (build es) (pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh)
        (.user (Action.Sqn_UE_Use ρ.supi ρ.idHN (union(ρ.SqnUE, ρ.dif)))) := by
    intro pρ ρ hsρ s
    exact (actionAt_build hd es _ _).2 ⟨_, s.event, by
      simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp]⟩
  have hu1 := use sρ
  have hu2 := use sρ'
  rw [← es1, ← es2, ← eS] at hu2
  have hp := huniq _ _ _ _ _ ⟨hu1, hu2⟩
  have hp' : pρ.length = pρ'.length := by omega
  have := s0.same_of_linear hl s0' (k := 0) (u := pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
    (by rw [hp']; simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
  omega

end Final

end «5G_aka».BB
