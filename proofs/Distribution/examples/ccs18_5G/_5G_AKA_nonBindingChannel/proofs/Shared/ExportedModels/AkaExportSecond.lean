-- Adapted from the AkaExport modules.
/- The counter argument of AKAPrintedSourcesProofs, the cancellation lemma of
AKAFixLabelProofs and the confirmation origin argument of AKABindOrigin, specialized
to the printed non-binding models and the UE's commitment to the HSS. -/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.Secrecy.Correspondence.NC_cleanAttack_secrecy_hss_supi_noRev
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.Replay.Checks

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

/-! # From `AkaExportInvSetup.lean` -/

-- Use the named trace on the DyLean side of the correspondence.
scoped instance akaExportTrace : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

#tamarin_proof_traces roles [("f1", Tamarin.Role.mac), ("f2", Tamarin.Role.kdf), ("f3", Tamarin.Role.kdf),
  ("f4", Tamarin.Role.kdf), ("f5", Tamarin.Role.kdf), ("f1_star", Tamarin.Role.kdf),
  ("f5_star", Tamarin.Role.kdf), ("KDF", Tamarin.Role.kdf), ("SHA256", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory
#tamarin_disjointness

/-! ## Terms -/

/-- `SNID = <'5G', idSN>`. -/
abbrev snid (sn : Bytes) : Bytes := ⟪pub "5G", sn⟫
/-- `RES_star = KDF(<CK, IK>, <SNID, RES, RAND>)` for the key `k`. -/
abbrev resStar (k R sn : Bytes) : Bytes := KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫)
/-- `K_seaf = KDF(KDF(<CK, IK>, <SNID, SQN ⊕ AK>), SNID)` for the key `k`. -/
abbrev kseaf (k R sn s : Bytes) : Bytes := KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn)

/-! ## Trace predicates -/

/-- `t` was revealed by someone: `Rev(X, t)` was logged. -/
def revOf (tr : ExecTrace) (t : Bytes) : Prop := ∃ j X, ActionAt tr j (LAction.user (Action.Rev X t))

/-- `X`'s secure channels were compromised. -/
def scRev (tr : ExecTrace) (X : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Rev X (pub "secureChannel")))

/-- `supi` subscribed to `idHN`. -/
def subAt (tr : ExecTrace) (supi idHN : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Subscribe supi idHN))

/-- The subscription of `supi` to `idHN` with the key `k`: the fresh values of one `add_subscription`
    step, which logged `Subscribe(supi, idHN)`. -/
def subRel (supi idHN k sqn : Bytes) (tr : ExecTrace) : Prop :=
  ∃ p, supi = freshAt p ∧ k = freshAt (p + 1) ∧ sqn = freshAt (p + 2) ∧
    ActionAt tr (p + 3) (LAction.user (Action.Subscribe supi idHN))

/-- `sk` is the secret key of the home network `idHN`: fresh values of one `init_homeNet` step. -/
def hnKey (idHN sk : Bytes) : Prop := ∃ q, sk = freshAt q ∧ idHN = freshAt (q + 1)

/-- A UE published `r` as its `RES_star`. -/
def resPub (tr : ExecTrace) (r : Bytes) : Prop :=
  ∃ j a b, ActionAt tr j (LAction.user (Action.Running a b ⟪pub "SEAF", pub "UE", ⟪pub "RES_star", r⟫⟫))

theorem revOf_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {t : Bytes} (h : revOf tr1 t) : revOf tr2 t :=
  let ⟨j, X, h⟩ := h; ⟨j, X, actionAt_later hle h⟩

theorem scRev_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {X : Bytes} (h : scRev tr1 X) : scRev tr2 X :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

theorem subAt_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {s h : Bytes} (h1 : subAt tr1 s h) : subAt tr2 s h :=
  let ⟨j, h1⟩ := h1; ⟨j, actionAt_later hle h1⟩

theorem subRel_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {s h k q : Bytes} (h1 : subRel s h k q tr1) :
    subRel s h k q tr2 :=
  let ⟨p, e1, e2, e3, h1⟩ := h1; ⟨p, e1, e2, e3, actionAt_later hle h1⟩

theorem resPub_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {r : Bytes} (h : resPub tr1 r) : resPub tr2 r :=
  let ⟨j, a, b, h⟩ := h; ⟨j, a, b, actionAt_later hle h⟩

/-! ## Labels -/

/-- The label of a subscriber key `k`: corrupt once revealed. -/
def kLab (k : Bytes) : Label where
  IsCorrupt tr := revOf tr ⟪pub "k", k⟫
  isCorrupt_mono _ _ hle := revOf_later hle

/-- The label of a home network's secret key: corrupt once revealed. -/
def skLab (sk : Bytes) : Label where
  IsCorrupt tr := revOf tr ⟪pub "skHN", sk⟫
  isCorrupt_mono _ _ hle := revOf_later hle

/-- The label of a SUPI: corrupt once revealed, once any secure channel is compromised, or once the
    secret key of its home network is revealed. -/
def supiLab (s : Bytes) : Label where
  IsCorrupt tr := revOf tr ⟪pub "supi", s⟫ ∨ (∃ X, scRev tr X) ∨
    ∃ idHN sk, subAt tr s idHN ∧ hnKey idHN sk ∧ revOf tr ⟪pub "skHN", sk⟫
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (revOf_later hle) (Or.imp (fun ⟨X, h⟩ => ⟨X, scRev_later hle h⟩)
      (fun ⟨idHN, sk, h1, h2, h3⟩ => ⟨idHN, sk, subAt_later hle h1, h2, revOf_later hle h3⟩))

/-- An HSS step for the subscriber of the key `k` (its SUPI subscribed to `hn`) logged
    both the serving network and its matching session key. -/
def hssSn (k sn K : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j hn supi p, supi = freshAt p ∧ k = freshAt (p + 1) ∧ subAt tr supi hn ∧
    ActionAt tr j (LAction.user (Action.Running hn supi ⟪pub "UE", pub "HSS", ⟪pub "snname", sn⟫⟫)) ∧
    ActionAt tr j (LAction.user (Action.Running hn supi ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", K⟫⟫))

theorem hssSn_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {k sn K : Bytes} (h : hssSn k sn K tr1) : hssSn k sn K tr2 :=
  let ⟨j, hn, supi, p, e1, e2, h1, h2, h3⟩ := h
  ⟨j, hn, supi, p, e1, e2, subAt_later hle h1, actionAt_later hle h2, actionAt_later hle h3⟩

/-- The protocol's part of the label of `KDF(args)`: corrupt once a UE published it as `RES_star`, or,
    for a `K_seaf = KDF(KDF(<CK, IK>, <SNID, s>), <'5G', idSN>)` of a key `k`, once `idSN`'s channels are
    compromised and an HSS ran with `k`'s subscriber on `idSN` (it sent `K_seaf` to `idSN`). -/
def kdfL (args : List Bytes) : Label where
  IsCorrupt tr := resPub tr (node "KDF" args) ∨ ∃ x sn, args = [x, snid sn] ∧ scRev tr sn ∧
    ∃ k R s, x = KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫) ∧ hssSn k sn (kseaf k R sn s) tr
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (resPub_later hle) (fun ⟨x, sn, e, h, k, R, s, ex, h'⟩ =>
      ⟨x, sn, e, scRev_later hle h, k, R, s, ex, hssSn_later hle h'⟩)

/-- The protocol's part of the labels of key derivations. -/
def kdfLab (h : String) (args : List Bytes) : Label :=
  if h = "KDF" then kdfL args
  else if h = "f5" ∨ h = "f1_star" ∨ h = "f5_star" ∨ h = "SHA256" then Label.pub else Label.secret

/-! ## The MAC predicate -/

/-- An HSS step logged `Running(idHN, supi, <'UE','HSS',<'supi', supi>>)` for the subscriber `supi` of
    the key `k`. -/
def hssAuth (tr : ExecTrace) (k : Bytes) : Prop :=
  ∃ j idHN supi p, supi = freshAt p ∧ k = freshAt (p + 1) ∧ subAt tr supi idHN ∧
    ActionAt tr j (LAction.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", ⟪pub "supi", supi⟫⟫))

theorem hssAuth_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {k : Bytes} (h : hssAuth tr1 k) : hssAuth tr2 k :=
  let ⟨j, idHN, supi, p, e1, e2, h1, h2⟩ := h; ⟨j, idHN, supi, p, e1, e2, subAt_later hle h1, actionAt_later hle h2⟩

/-- `f1(k, m)`: for `m = <SQN, RAND>` (`AUTN`), an HSS authenticated with `k`, and its step logged
    `Src(RAND, AUTN)`. -/
def macOk (tr : ExecTrace) (k m : Bytes) : Prop := (∀ s r, m = ⟪s, r⟫ → hssAuth tr k ∧
  ∃ j, ActionAt tr j (LAction.user (Action.Src r ⟪xor(s, f5(k, r)), f1(k, ⟪s, r⟫)⟫))) ∧
  (m = pub "SEAF" → ∃ k' R sn s, k = kseaf k' R sn s ∧ hssSn k' sn k tr)

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := macOk tr.erase k m
  kdfLabel h args := kdfLab h args

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle h
    refine ⟨fun s r hm => ?_, fun hm => ?_⟩
    · obtain ⟨h1, j, h2⟩ := h.1 s r hm
      exact ⟨hssAuth_later (Trace.erase.mono tr1 tr2 hle) h1, j, actionAt_later (Trace.erase.mono tr1 tr2 hle) h2⟩
    · obtain ⟨k', R, sn, s, e, h1⟩ := h.2 hm
      exact ⟨k', R, sn, s, e, hssSn_later (Trace.erase.mono tr1 tr2 hle) h1⟩

#tamarin_proof_bytes

/-! ## Invariants of facts -/

/-- `s` is not a pair. `K_seaf`'s inner derivation `KDF(<CK, IK>, <SNID, s>)` would otherwise look like a
    `RES_star = KDF(<CK, IK>, <SNID, RES, RAND>)`; honest parties use `s = SQN ⊕ AK`. -/
def notPair (s : Bytes) : Prop := ∀ a b, s ≠ ⟪a, b⟫


/-- A subscriber key: fresh, with its label. -/
def kOk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = kLab k ∧ k.HasUsage Usage.nothing tr ∧ isFresh k = true

/-- A SUPI: fresh, with its label. -/
def supiOk (s : Bytes) (tr : ProofTrace) : Prop :=
  s.Invariant tr ∧ s.label tr = supiLab s ∧ s.HasUsage Usage.nothing tr ∧ isFresh s = true

/-- A home network's secret key: fresh, with its label. -/
def skOk (sk : Bytes) (tr : ProofTrace) : Prop :=
  sk.Invariant tr ∧ sk.label tr = skLab sk ∧ sk.HasUsage Usage.nothing tr ∧ isFresh sk = true

/-- A subscription and its values. -/
def ltkOk (supi idHN k sqn : Bytes) (tr : ProofTrace) : Prop :=
  subRel supi idHN k sqn tr.erase ∧ kOk k tr ∧ supiOk supi tr ∧ sqn.Publishable tr ∧ idHN.Publishable tr

/-- An honest HSS `hn` sent `K` to the SEAF `sn`: `K = K_seaf` for a subscriber key of `hn`, and it
    logged `Running(hn, sn, <'SEAF','HSS',<'K_seaf', K>>)`. -/
def kseafOk (sn hn K : Bytes) (tr : ProofTrace) : Prop :=
  (∃ j, ActionAt tr.erase j (LAction.user (Action.Running hn sn ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", K⟫⟫))) ∧
  ∃ k R s supi sqn, K = kseaf k R sn s ∧ subRel supi hn k sqn tr.erase ∧ kOk k tr ∧ (snid sn).Publishable tr ∧
    s.Publishable tr ∧ notPair s ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Running hn supi ⟪pub "UE", pub "HSS", ⟪pub "snname", sn⟫⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Running hn supi ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", K⟫⟫))

/-- The `aia` of an honest HSS step: `K = K_seaf` and `HX = SHA256(RES_star, RAND)` for its key, serving
    network and counter `Sqn`, and the step logged `Src(RAND, AUTN)` for that counter. -/
def aiaSrc (R HX K : Bytes) (tr : ExecTrace) : Prop :=
  ∃ k sn Sqn j, K = kseaf k R sn (xor(Sqn, f5(k, R))) ∧ HX = SHA256(resStar k R sn, R) ∧
    ActionAt tr j (LAction.user (Action.Src R ⟪xor(Sqn, f5(k, R)), f1(k, ⟪Sqn, R⟫)⟫))

theorem aiaSrc_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {R HX K : Bytes} (h : aiaSrc R HX K tr1) :
    aiaSrc R HX K tr2 :=
  let ⟨k, sn, Sqn, j, e1, e2, h⟩ := h; ⟨k, sn, Sqn, j, e1, e2, actionAt_later hle h⟩

/-- A `K_seaf` that the SEAF `sn` received from `hn`: injected (then publishable), or an honest HSS's. -/
def aiaOk (sn hn K : Bytes) (tr : ProofTrace) : Prop :=
  K.Invariant tr ∧ ((scRev tr.erase hn ∧ K.Publishable tr) ∨ kseafOk sn hn K tr)

/-- The UE `s` ran with the serving network `sn` (`Running(s, sn, <'SEAF','UE',<'supi', s>>)`), or a key
    of `s` was revealed by `s` (what the HSS knows when it confirms `s` to the SEAF, from the `RES_star`). -/
def ueAgrS (sn s : Bytes) (tr : ExecTrace) : Prop :=
  (∃ j, ActionAt tr j (LAction.user (Action.Running s sn ⟪pub "SEAF", pub "UE", ⟪pub "supi", s⟫⟫))) ∨
    ∃ j k, ActionAt tr j (LAction.user (Action.Rev s ⟪pub "k", k⟫))

theorem ueAgrS_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {sn s : Bytes} (h : ueAgrS sn s tr1) :
    ueAgrS sn s tr2 :=
  h.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩) (fun ⟨j, k, hj⟩ => ⟨j, k, actionAt_later hle hj⟩)

/-- An honest HSS `hn` sent the SUPI `s` to the SEAF `sn`: a subscriber of `hn`, and it logged
    `Running(hn, sn, <'SEAF','HSS',<'supi', s>>)`. -/
def supiAgr (sn hn s : Bytes) (tr : ProofTrace) : Prop :=
  (∃ j, ActionAt tr.erase j (LAction.user (Action.Running hn sn ⟪pub "SEAF", pub "HSS", ⟪pub "supi", s⟫⟫))) ∧
  (∃ k sqn, subRel s hn k sqn tr.erase ∧ supiOk s tr) ∧ ueAgrS sn s tr.erase

/-- A SUPI that the SEAF `sn` received from `hn`: injected, or an honest HSS's. -/
def acaOk (sn hn s : Bytes) (tr : ProofTrace) : Prop := s.Invariant tr ∧ (scRev tr.erase hn ∨ supiAgr sn hn s tr)

/-- What an honest sender `A` sends to `B` in a secure channel, as the receivers need it; for the SEAF's
    `ac`, its `Running` on the `K_seaf` it received with the `RAND` whose `SHA256(RES_star, RAND)` it checked. -/
def chanHonest (A B m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ → kseafOk B A K tr ∧ aiaSrc R HX K tr.erase) ∧
  (∀ s, m = ⟪pub "aca", ⟪pub "confirm", s⟫⟫ → supiAgr B A s tr) ∧
  (∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → ∃ R K,
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Running A B ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", K⟫⟫))) ∧
    (scRev tr.erase B ∨ aiaSrc R (SHA256(r, R)) K tr.erase))

/-- The parts of channel messages that their receivers publish or store as public: the `RES_star` of `ac`,
    the `RAND` and `AUTN` of `aia`, the contents of `air` (the SUCI and `SNID`). -/
def pubParts (m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → r.Publishable tr) ∧
  (∀ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ → R.Publishable tr ∧ AU.Publishable tr) ∧
  (∀ x, m = ⟪pub "air", x⟫ → x.Publishable tr)

/-- A message in a secure channel from `A` to `B`: injected (then publishable), or an honest sender's. -/
def chanOk (A B m : Bytes) (tr : ProofTrace) : Prop :=
  m.Invariant tr ∧ (∀ tr', tr ≤ tr' → scRev tr'.erase B → m.Publishable tr') ∧ pubParts m tr ∧
    ((scRev tr.erase A ∧ m.Publishable tr) ∨ chanHonest A B m tr)

/-- The HSS of `supi` ran with it, or `supi`'s key was revealed (what a UE knows after the HSS's MAC). -/
def ueAuth (supi idHN k : Bytes) (tr : ExecTrace) : Prop :=
  (∃ j, ActionAt tr j (LAction.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", ⟪pub "supi", supi⟫⟫))) ∨
    ∃ j, ActionAt tr j (LAction.user (Action.Rev supi ⟪pub "k", k⟫))

theorem ueAuth_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {s h k : Bytes} (h1 : ueAuth s h k tr1) :
    ueAuth s h k tr2 :=
  h1.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩) (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩)

/-- The values of an HSS session. -/
def hssOk (idHN supi idSN SNID k Sqn XRES RAND sqn : Bytes) (tr : ProofTrace) : Prop :=
  ltkOk supi idHN k sqn tr ∧ SNID = snid idSN ∧ XRES = resStar k RAND idSN ∧ RAND.Publishable tr ∧
    isFresh RAND = true ∧ Sqn.Publishable tr ∧ idSN.Publishable tr ∧ notPair (xor(Sqn, f5(k, RAND))) ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Running idHN idSN ⟪pub "SEAF", pub "HSS", ⟪pub "supi", supi⟫⟫))) ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Src RAND ⟪xor(Sqn, f5(k, RAND)), f1(k, ⟪Sqn, RAND⟫)⟫))

/-! ### On later traces -/

section Later

variable {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
include hle

theorem pub_later {x : Bytes} (h : x.Publishable tr1) : x.Publishable tr2 := Bytes.Publishable.mono_fast _ _ _ hle h
theorem inv_later' {x : Bytes} (h : x.Invariant tr1) : x.Invariant tr2 := Bytes.Invariant.mono_fast _ _ _ hle h
theorem erase_later : tr1.erase ≤ tr2.erase := Trace.erase.mono tr1 tr2 hle

theorem kOk_later {k : Bytes} (h : kOk k tr1) : kOk k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩; ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩
theorem supiOk_later {s : Bytes} (h : supiOk s tr1) : supiOk s tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩; ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩
theorem skOk_later {s : Bytes} (h : skOk s tr1) : skOk s tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩; ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

theorem ltkOk_later {s h k q : Bytes} (h1 : ltkOk s h k q tr1) : ltkOk s h k q tr2 :=
  ⟨subRel_later (erase_later hle) h1.1, kOk_later hle h1.2.1, supiOk_later hle h1.2.2.1, pub_later hle h1.2.2.2.1,
    pub_later hle h1.2.2.2.2⟩

theorem kseafOk_later {sn hn K : Bytes} (h : kseafOk sn hn K tr1) : kseafOk sn hn K tr2 := by
  obtain ⟨⟨j, hj⟩, k, R, s, supi, sqn, e, h1, h2, h3, h4, h5, j', hj', hK⟩ := h
  exact ⟨⟨j, actionAt_later (erase_later hle) hj⟩, k, R, s, supi, sqn, e, subRel_later (erase_later hle) h1,
    kOk_later hle h2, pub_later hle h3, pub_later hle h4, h5, j', actionAt_later (erase_later hle) hj',
    actionAt_later (erase_later hle) hK⟩

theorem aiaOk_later {sn hn K : Bytes} (h : aiaOk sn hn K tr1) : aiaOk sn hn K tr2 :=
  ⟨inv_later' hle h.1, h.2.imp (fun ⟨h1, h2⟩ => ⟨scRev_later (erase_later hle) h1, pub_later hle h2⟩)
    (kseafOk_later hle)⟩

theorem supiAgr_later {sn hn s : Bytes} (h : supiAgr sn hn s tr1) : supiAgr sn hn s tr2 := by
  obtain ⟨⟨j, hj⟩, ⟨k, sqn, h1, h2⟩, h3⟩ := h
  exact ⟨⟨j, actionAt_later (erase_later hle) hj⟩, ⟨k, sqn, subRel_later (erase_later hle) h1, supiOk_later hle h2⟩,
    ueAgrS_later (erase_later hle) h3⟩

theorem acaOk_later {sn hn s : Bytes} (h : acaOk sn hn s tr1) : acaOk sn hn s tr2 :=
  ⟨inv_later' hle h.1, h.2.imp (scRev_later (erase_later hle)) (supiAgr_later hle)⟩

theorem chanOk_later {A B m : Bytes} (h : chanOk A B m tr1) : chanOk A B m tr2 :=
  ⟨inv_later' hle h.1, fun tr' h2 hs => h.2.1 tr' (Trace.le_trans _ _ _ hle h2) hs,
    ⟨fun r s n e => pub_later hle (h.2.2.1.1 r s n e),
      fun R HX K AU e => ⟨pub_later hle (h.2.2.1.2.1 R HX K AU e).1, pub_later hle (h.2.2.1.2.1 R HX K AU e).2⟩,
      fun x e => pub_later hle (h.2.2.1.2.2 x e)⟩,
    h.2.2.2.imp (fun ⟨h1, h2⟩ => ⟨scRev_later (erase_later hle) h1, pub_later hle h2⟩)
      (fun hh => ⟨fun R HX K AU e => ⟨kseafOk_later hle (hh.1 R HX K AU e).1,
          aiaSrc_later (erase_later hle) (hh.1 R HX K AU e).2⟩, fun s e => supiAgr_later hle (hh.2.1 s e),
        fun r s n e => let ⟨R, K, ⟨j, hj⟩, h⟩ := hh.2.2 r s n e
          ⟨R, K, ⟨j, actionAt_later (erase_later hle) hj⟩,
            h.imp (scRev_later (erase_later hle)) (aiaSrc_later (erase_later hle))⟩⟩)⟩

theorem hssOk_later {idHN supi idSN SNID k Sqn XRES RAND sqn : Bytes}
    (h : hssOk idHN supi idSN SNID k Sqn XRES RAND sqn tr1) : hssOk idHN supi idSN SNID k Sqn XRES RAND sqn tr2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨j, hj⟩, j', hj'⟩ := h
  exact ⟨ltkOk_later hle h1, h2, h3, pub_later hle h4, h5, pub_later hle h6, pub_later hle h7, h8,
    ⟨j, actionAt_later (erase_later hle) hj⟩, j', actionAt_later (erase_later hle) hj'⟩

end Later

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS A B m => chanOk A B m tr
    | .Sec A B m => chanOk A B m tr
    | .RcvS A B m => chanOk A B m tr
    | .SEAF idSN SNID => SNID = snid idSN ∧ idSN.Publishable tr
    | .HSS idHN sk => hnKey idHN sk ∧ skOk sk tr ∧ idHN.Publishable tr
    | .Pk idHN p => ∃ sk, p = pk(sk) ∧ hnKey idHN sk ∧ skOk sk tr ∧ idHN.Publishable tr
    | .Ltk_Sym supi idHN k sqn => ltkOk supi idHN k sqn tr
    | .Sqn_UE _ _ Sqn _ count => Sqn.Publishable tr ∧ count.Publishable tr
    | .Sqn_HSS _ _ Sqn _ count => Sqn.Publishable tr ∧ count.Publishable tr
    | .St_1_UE _ supi idHN k sqn => ltkOk supi idHN k sqn tr
    | .St_1_SEAF _ idSN SNID cs idHN =>
        SNID = snid idSN ∧ idSN.Publishable tr ∧ cs.Publishable tr ∧ idHN.Publishable tr
    | .St_1_HSS _ idHN supi suci idSN SNID k Sqn XRES RAND sqn _ =>
        hssOk idHN supi idSN SNID k Sqn XRES RAND sqn tr ∧ suci.Publishable tr
    | .St_2_SEAF _ idSN SNID cs idHN RAND HX K =>
        SNID = snid idSN ∧ idSN.Publishable tr ∧ cs.Publishable tr ∧ idHN.Publishable tr ∧
          RAND.Publishable tr ∧ HX.Invariant tr ∧ aiaOk idSN idHN K tr ∧
          (∃ j, ActionAt tr.erase j (LAction.user (Action.Running idSN idHN
            ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", K⟫⟫))) ∧
          (scRev tr.erase idHN ∨ aiaSrc RAND HX K tr.erase)
    | .St_2_UE _ supi idHN k sqn idSN K => ltkOk supi idHN k sqn tr ∧ K.Invariant tr ∧ ueAuth supi idHN k tr.erase ∧
        ∃ R s, K = kseaf k R idSN s ∧ notPair s
    | .St_3_SEAF _ idSN SNID cs idHN RAND RES K =>
        SNID = snid idSN ∧ idSN.Publishable tr ∧ cs.Publishable tr ∧ idHN.Publishable tr ∧
          RAND.Publishable tr ∧ RES.Publishable tr ∧ aiaOk idSN idHN K tr
    | .St_4_SEAF _ idSN _ _ idHN _ _ K supi => aiaOk idSN idHN K tr ∧ acaOk idSN idHN supi tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | SndS A B m => exact chanOk_later hle h
    | Sec A B m => exact chanOk_later hle h
    | RcvS A B m => exact chanOk_later hle h
    | SEAF idSN SNID => exact ⟨h.1, pub_later hle h.2⟩
    | HSS idHN sk => exact ⟨h.1, skOk_later hle h.2.1, pub_later hle h.2.2⟩
    | Pk idHN p =>
      obtain ⟨sk, e, h1, h2, h3⟩ := h
      exact ⟨sk, e, h1, skOk_later hle h2, pub_later hle h3⟩
    | Ltk_Sym supi idHN k sqn => exact ltkOk_later hle h
    | Sqn_UE _ _ Sqn _ count => exact ⟨pub_later hle h.1, pub_later hle h.2⟩
    | Sqn_HSS _ _ Sqn _ count => exact ⟨pub_later hle h.1, pub_later hle h.2⟩
    | St_1_UE _ supi idHN k sqn => exact ltkOk_later hle h
    | St_1_SEAF _ idSN SNID cs idHN => exact ⟨h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
    | St_1_HSS _ idHN supi suci idSN SNID k Sqn XRES RAND sqn _ => exact ⟨hssOk_later hle h.1, pub_later hle h.2⟩
    | St_2_SEAF _ idSN SNID cs idHN RAND HX K =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨j, h8⟩, h9⟩ := h
      exact ⟨h1, pub_later hle h2, pub_later hle h3, pub_later hle h4, pub_later hle h5, inv_later' hle h6,
        aiaOk_later hle h7, ⟨j, actionAt_later (erase_later hle) h8⟩,
        h9.imp (scRev_later (erase_later hle)) (aiaSrc_later (erase_later hle))⟩
    | St_2_UE _ supi idHN k sqn _ K =>
      exact ⟨ltkOk_later hle h.1, inv_later' hle h.2.1, ueAuth_later (erase_later hle) h.2.2.1, h.2.2.2⟩
    | St_3_SEAF _ idSN SNID cs idHN RAND RES K =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨h1, pub_later hle h2, pub_later hle h3, pub_later hle h4, pub_later hle h5, pub_later hle h6,
        aiaOk_later hle h7⟩
    | St_4_SEAF _ idSN _ _ idHN _ _ K supi => exact ⟨aiaOk_later hle h.1, acaOk_later hle h.2⟩

/-! ## Invariants of actions -/

/-- `X` is an honest party of the event. -/
def honestIn (X : Bytes) (acts : List (LAction Action)) : Prop := LAction.user (Action.Honest X) ∈ acts

/-- A reveal names the owners of what it reveals: a subscriber key's reveal also logs the reveals by
    its SUPI and home network, a SUPI's the reveal by the SUPI, a home network key's is by its network. -/
def revOk (X t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  (∀ k, t = ⟪pub "k", k⟫ → ∃ supi idHN sqn, subRel supi idHN k sqn tr ∧
      LAction.user (Action.Rev supi ⟪pub "k", k⟫) ∈ acts ∧ LAction.user (Action.Rev idHN ⟪pub "k", k⟫) ∈ acts) ∧
  (∀ s, t = ⟪pub "supi", s⟫ → ∃ idHN k sqn, subRel s idHN k sqn tr ∧
      LAction.user (Action.Rev s ⟪pub "supi", s⟫) ∈ acts ∧ LAction.user (Action.Rev idHN ⟪pub "supi", s⟫) ∈ acts) ∧
  (∀ sk, t = ⟪pub "skHN", sk⟫ → hnKey X sk)

/-- A UE's `RES_star`, with the companions of its `Running` that the HSS's agreement lemmas need. -/
def runOk (t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∀ r, t = ⟪pub "SEAF", pub "UE", ⟪pub "RES_star", r⟫⟫ → ∃ k R sn supi idHN sqn, r = resStar k R sn ∧
    subRel supi idHN k sqn tr ∧
    LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "snname", sn⟫⟫) ∈ acts ∧
    LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "supi", supi⟫⟫) ∈ acts ∧
    LAction.user (Action.Running supi sn ⟪pub "SEAF", pub "UE", ⟪pub "supi", supi⟫⟫) ∈ acts ∧
    ∃ S, LAction.user (Action.Running supi idHN
        ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", kseaf k R sn (xor(S, f5(k, R)))⟫⟫) ∈ acts ∧
      ((∃ j, ActionAt tr j (LAction.user (Action.Src R ⟪xor(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫))) ∨
        ∃ j, ActionAt tr j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)))

/-- A reveal of some subscriber key by an honest party of the event. -/
def kRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∃ X key j, ActionAt tr j (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧ honestIn X acts

/-- A compromise of the channels of an honest party of the event. -/
def scRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop := ∃ X, scRev tr X ∧ honestIn X acts

/-- The agreements that the lemmas ask of a commit `Commit(a, b, t)` (or `CommitConf`). For the HSS's
    `K_seaf` with the UE: the UE's `Running` on its `K_seaf` with the counter `S` that the MAC carried, the
    `Src` of that MAC and the HSS's own `Src` of its counter `Sqn` (one step logs `Src` per fresh `RAND`,
    so `S = Sqn`, which the lemma's proof concludes from the origins of `Src`). For the HSS's `K_seaf` with
    the SEAF the same, from the SEAF's `Running` on the `K_seaf` of the `aia` whose `RAND` its `ac` names. The
    UE's agreement with the HSS on the serving network at key confirmation (`CommitConf`), from the MAC
    `f1(K_seaf, 'SEAF')`. -/
def commitOk (a b t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  (∀ x, t = ⟪pub "HSS", pub "UE", ⟪pub "snname", x⟫⟫ ∨ t = ⟪pub "HSS", pub "UE", ⟪pub "supi", x⟫⟫ ∨
      t = ⟪pub "UE", pub "HSS", ⟪pub "supi", x⟫⟫ →
    (∃ j, ActionAt tr j (LAction.user (Action.Running b a t))) ∨ kRevH acts tr) ∧
  (∀ x, t = ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", x⟫⟫ ∨ t = ⟪pub "SEAF", pub "HSS", ⟪pub "supi", x⟫⟫ →
    (∃ j, ActionAt tr j (LAction.user (Action.Running b a t))) ∨ scRevH acts tr) ∧
  (∀ y, t = ⟪pub "SEAF", pub "UE", y⟫ →
    ((∀ x, y = ⟪pub "supi", x⟫ → ∃ j, ActionAt tr j (LAction.user (Action.Running b a t))) ∧
      ∃ t2 j, ActionAt tr j (LAction.user (Action.Running b a t2))) ∨ kRevH acts tr ∨ scRevH acts tr) ∧
  (∀ x, t = ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", x⟫⟫ →
    (∃ k R sn Sqn S j j1 j2, x = kseaf k R sn (xor(Sqn, f5(k, R))) ∧
      ActionAt tr j (LAction.user (Action.Running b a
        ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", kseaf k R sn (xor(S, f5(k, R)))⟫⟫)) ∧
      ActionAt tr j1 (LAction.user (Action.Src R ⟪xor(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫)) ∧
      ActionAt tr j2 (LAction.user (Action.Src R ⟪xor(Sqn, f5(k, R)), f1(k, ⟪Sqn, R⟫)⟫))) ∨ kRevH acts tr) ∧
  (∀ x, t = ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", x⟫⟫ →
    (∃ k R sn Sqn S j j1 j2, x = kseaf k R sn (xor(Sqn, f5(k, R))) ∧
      ActionAt tr j (LAction.user (Action.Running b a
        ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", kseaf k R sn (xor(S, f5(k, R)))⟫⟫)) ∧
      ActionAt tr j1 (LAction.user (Action.Src R ⟪xor(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫)) ∧
      ActionAt tr j2 (LAction.user (Action.Src R ⟪xor(Sqn, f5(k, R)), f1(k, ⟪Sqn, R⟫)⟫))) ∨ scRevH acts tr) ∧
  (∀ x, t = ⟪pub "UE", pub "HSS", ⟪pub "snname", x⟫⟫ → LAction.user (Action.CommitConf a b t) ∈ acts →
    (∃ j, ActionAt tr j (LAction.user (Action.Running b a t))) ∨ kRevH acts tr)

/-- What the secrecy lemmas ask of `Secret(a, l, t)`. -/
def secretOk (l t : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (l = pub "k" → ∃ supi idHN sqn, subRel supi idHN t sqn tr.erase ∧ honestIn idHN acts ∧ kOk t tr) ∧
  (l = pub "key" → t.Invariant tr ∧ (scRevH acts tr.erase ∨
      ∃ k R sn s supi idHN sqn, t = kseaf k R sn s ∧ subRel supi idHN k sqn tr.erase ∧ kOk k tr ∧
        honestIn sn acts ∧ honestIn idHN acts ∧ (snid sn).Publishable tr ∧ s.Publishable tr ∧ notPair s)) ∧
  (l = pub "supi" → t.Invariant tr ∧ ((∃ X, scRev tr.erase X) ∨
      ∃ idHN k sqn, subRel t idHN k sqn tr.erase ∧ supiOk t tr ∧ honestIn t acts ∧ honestIn idHN acts))

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Rev X t => revOk X t acts tr.erase
    | .Subscribe s h => (∃ p, s = freshAt p ∧ tr.length = p + 3) ∧
        ∃ sqn, acts = [LAction.user (Action.Subscribe s h), LAction.user (Action.Sqn_Create s h sqn)]
    | .Running _ _ t => runOk t acts tr.erase
    | .Commit a b t => commitOk a b t acts tr.erase
    | .CommitConf a b t => commitOk a b t acts tr.erase ∧
        (∀ key, t = ⟪pub "UE", pub "HSS", pub "K_seaf", key⟫ →
          (∃ j, ActionAt tr.erase j (.user (Action.Running b a t))) ∨ kRevH acts tr.erase)
    | .Secret _ l t => secretOk l t acts tr
    | .Injected x => x.Publishable tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples
#tamarin_proof_kit

/-! ## The labels of fresh values (`RuleInvF`) -/

/-- Every fresh value public. -/
def pubL {V : Type} : V → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)
/-- `init_homeNet`: `sk_HN` (fresh value 0) with its label, `idHN` public. -/
def homeL {V : Type} : V → Nat → (Bytes → Label) × Usage :=
  fun _ i => (fun v => if i = 0 then skLab v else Label.pub, Usage.nothing)
/-- `add_subscription`: `supi` (0) and `k` (1) with their labels, `sqn_root` public. -/
def subL {V : Type} : V → Nat → (Bytes → Label) × Usage :=
  fun _ i => (fun v => if i = 0 then supiLab v else if i = 1 then kLab v else Label.pub, Usage.nothing)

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

theorem role_f1 : AppRoles.role "f1" = some .mac := rfl
theorem role_f2 : AppRoles.role "f2" = some .kdf := rfl
theorem role_f3 : AppRoles.role "f3" = some .kdf := rfl
theorem role_f4 : AppRoles.role "f4" = some .kdf := rfl
theorem role_f5 : AppRoles.role "f5" = some .kdf := rfl
theorem role_f1s : AppRoles.role "f1_star" = some .kdf := rfl
theorem role_f5s : AppRoles.role "f5_star" = some .kdf := rfl
theorem role_KDF : AppRoles.role "KDF" = some .kdf := rfl
theorem role_SHA : AppRoles.role "SHA256" = some .kdf := rfl

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A pair is not a public constant. -/
theorem pair_ne_pub (a b : Bytes) (s : String) : ⟪a, b⟫ ≠ pub s := by
  rw [hpair]; intro h
  have := congrArg (fun x => (Literal.bytesToLiteral x : Option ByteArray)) h
  simp only [bytes_disjoint.lit_node] at this
  simp [Tamarin.pub, Literal.bytesToLiteral_literalToBytes] at this

theorem kdfLab_KDF (args : List Bytes) : kdfLab "KDF" args = kdfL args := by simp [kdfLab]
theorem kdfLab_secret {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4") (args : List Bytes) :
    kdfLab c args = Label.secret := by
  rcases hc with rfl | rfl | rfl <;> simp [kdfLab]
theorem kdfLab_pub {c : String} (hc : c = "f5" ∨ c = "f1_star" ∨ c = "f5_star" ∨ c = "SHA256") (args : List Bytes) :
    kdfLab c args = Label.pub := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [kdfLab]

/-- `f2`, `f3`, `f4` of the key `k` are corrupt only if `k` is. -/
theorem fk_corrupt {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4") {k R : Bytes} {tr : ProofTrace}
    {trL : ExecTrace} (h : ((node c [k, R]).label tr).IsCorrupt trL) : (k.label tr).IsCorrupt trL := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl | rfl <;> decide
  rcases kdf_corrupt hrole hcr h with h1 | h1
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

/-- **`K_seaf` is corrupt only if its serving network's channels are compromised (and an HSS ran with the key's
    subscriber on it), a UE published it or
    its inner derivation as `RES_star`, or its key is corrupt.** -/
theorem kseaf_corrupt {k R sn s : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((kseaf k R sn s).label tr).IsCorrupt trL) :
    (scRev trL sn ∧ hssSn k sn (kseaf k R sn s) trL) ∨ resPub trL (kseaf k R sn s) ∨
      resPub trL (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫)) ∨
      (k.label tr).IsCorrupt trL := by
  have e : kseaf k R sn s = node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] := hKDF _ _
  rw [e] at h
  rcases kdf_corrupt role_KDF (by decide) h with h1 | h1
  · change (kdfLab "KDF" _).IsCorrupt trL at h1
    rw [kdfLab_KDF] at h1
    rcases h1 with h1 | ⟨x, s', he, hs, k', R', s'', hx, hsn⟩
    · exact .inr (.inl (e ▸ h1))
    · simp only [List.cons.injEq, and_true] at he
      have := tuple_inj sig_known rfl (by simp) he.2
      simp only [List.cons.injEq, and_true, true_and] at this
      subst this
      have ex := he.1.trans hx
      rw [hKDF, hKDF] at ex
      have e1 := (node_inj ex).2
      simp only [List.cons.injEq, and_true] at e1
      have e2 := tuple_inj sig_known rfl (xs := [f3(k, R), f4(k, R)]) (ys := [f3(k', R'), f4(k', R')]) (by simp) e1.1
      simp only [List.cons.injEq, and_true] at e2
      rw [hf3, hf3] at e2
      have e3 := (node_inj e2.1).2
      simp only [List.cons.injEq, and_true] at e3
      have eqK : kseaf k R sn s = kseaf k' R' sn s'' := by
        unfold kseaf
        rw [← hKDF, ← hKDF] at ex
        rw [ex]
      exact .inl ⟨hs, by rw [eqK, e3.1]; exact hsn⟩
  · have hi := h1 (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫)) (by simp)
    have e2 : KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫) = node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫] := hKDF _ _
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

/-- `K_seaf` determines its key, `RAND`, serving network and `SQN ⊕ AK`. -/
theorem kseaf_inj {k R sn s k' R' sn' s' : Bytes} (e : kseaf k R sn s = kseaf k' R' sn' s') :
    k = k' ∧ R = R' ∧ sn = sn' ∧ s = s' := by
  have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
      node "KDF" [KDF(⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', s'⟫), snid sn'] := by
    rw [← hKDF, ← hKDF]; exact e
  have ea := (node_inj e').2
  simp only [List.cons.injEq, and_true] at ea
  rw [hKDF, hKDF] at ea
  have eb := (node_inj ea.1).2
  simp only [List.cons.injEq, and_true] at eb
  have e1 := tuple_inj sig_known rfl (xs := [f3(k, R), f4(k, R)]) (ys := [f3(k', R'), f4(k', R')]) (by simp) eb.1
  simp only [List.cons.injEq, and_true] at e1
  rw [hf3, hf3] at e1
  have e3 := (node_inj e1.1).2
  simp only [List.cons.injEq, and_true] at e3
  have e2 := tuple_inj sig_known rfl (xs := [snid sn, s]) (ys := [snid sn', s']) (by simp) eb.2
  simp only [List.cons.injEq, and_true] at e2
  have e4 := tuple_inj sig_known rfl (xs := [pub "5G", sn]) (ys := [pub "5G", sn']) (by simp) e2.1
  simp only [List.cons.injEq, and_true, true_and] at e4
  exact ⟨e3.1, e3.2, e4, e2.2⟩

/-- The printed source orders the mask before the sequence number. -/
theorem mask_union (k r a b : Bytes) :
    xor(f5(k, r), union(a, b)) = xor(union(a, b), f5(k, r)) := by
  rw [xor2, xor2]
  apply mkXor_eq_of_parity
  intro x
  simp [List.count_append, Nat.add_comm]

theorem printed_flat (a b c d : Bytes) : (⟪a, b, ⟪c, d⟫⟫ : Bytes) = ⟪a, b, c, d⟫ := rfl

/-! # From `AkaExportRulesG1.lean` -/

/-! ## Helpers of group G1 -/

theorem g1_union2 (a b : Bytes) : union(a, b) = mkUnion [a, b] := by
  unfold Tamarin.app; simp [sig_multiset]

theorem g1_hpk (x : Bytes) : pk(x) = node "pk" [x] :=
  app_reserved sig_known (by simp [Semantics.Signature.dhSyms, sig_multiset, sig_dh, sig_xor]) (by decide) (by decide)

/-- A value whose label is corrupt now is publishable. -/
theorem g1_pub_of_corrupt {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hc : (x.label tr).IsCorrupt tr.erase) :
    x.Publishable tr :=
  ⟨hi, fun _ hle _ => (x.label tr).isCorrupt_mono _ _ hle hc⟩

theorem g1_union_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (union(a, b)).Publishable tr := by
  rw [g1_union2]
  exact mkUnion_publishable (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)

theorem g1_union_args_pub {a b : Bytes} {tr : ProofTrace} (h : (union(a, b)).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr := by
  rw [g1_union2] at h
  exact ⟨mkUnion_args_publishable h a (by simp), mkUnion_args_publishable h b (by simp)⟩

/-- Tuples with different tags differ. -/
theorem g1_tag_ne {s t : String} (hst : s ≠ t) {b b' : Bytes} {r r' : List Bytes}
    (h : tuple sig (pub s :: b :: r) = tuple sig (pub t :: b' :: r')) : False :=
  pub_ne hst (tuple_head h)

/-- An `ac` message that is publishable has a publishable `RES_star`. -/
theorem g1_ac_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) :
    ∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → r.Publishable tr := by
  intro r s n e
  subst e
  have h1 := tuple_args_publishable sig_known rfl hm (by simp) ⟪r, s, n⟫ (by simp)
  exact tuple_args_publishable sig_known rfl h1 (by simp) r (by simp)

/-- An `aia` message that is publishable has a publishable `RAND` and `AUTN`. -/
theorem g1_aia_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) :
    ∀ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ → R.Publishable tr ∧ AU.Publishable tr := by
  intro R HX K AU e
  subst e
  have h1 := tuple_args_publishable sig_known rfl hm (by simp) ⟪R, HX, K, AU⟫ (by simp)
  exact ⟨tuple_args_publishable sig_known rfl h1 (by simp) R (by simp),
    tuple_args_publishable sig_known rfl h1 (by simp) AU (by simp)⟩

/-- An `air` message that is publishable has a publishable content. -/
theorem g1_air_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) :
    ∀ x, m = ⟪pub "air", x⟫ → x.Publishable tr := by
  intro x e
  subst e
  exact tuple_args_publishable sig_known rfl hm (by simp) x (by simp)

/-- The parts of a publishable channel message are publishable. -/
theorem g1_pubParts_of_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) : pubParts m tr :=
  ⟨g1_ac_pub hm, g1_aia_pub hm, g1_air_pub hm⟩

/-- A reveal of something other than a subscriber key, SUPI or home network key. -/
theorem g1_revOk_other {X t : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (hk : ∀ k, t ≠ ⟪pub "k", k⟫) (hs : ∀ s, t ≠ ⟪pub "supi", s⟫) (hsk : ∀ sk, t ≠ ⟪pub "skHN", sk⟫) :
    revOk X t acts tr :=
  ⟨fun k e => absurd e (hk k), fun s e => absurd e (hs s), fun sk e => absurd e (hsk sk)⟩

theorem g1_pubsc_ne (s : String) (x : Bytes) : pub "secureChannel" ≠ ⟪pub s, x⟫ :=
  fun e => pair_ne_pub _ _ _ e.symm

/-- `<tag, x>` differs from `<tag', y>` for different tags. -/
theorem g1_pair_tag_ne {s t : String} (hst : s ≠ t) (x y : Bytes) : (⟪pub s, x⟫ : Bytes) ≠ ⟪pub t, y⟫ :=
  fun e => g1_tag_ne hst (r := []) (r' := []) e

theorem g1_pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

/-- A publishable message in a secure channel that is neither `aia` nor `aca`. -/
theorem g1_chanOk_of_pub {A B m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr)
    (haia : ∀ R HX K AU, m ≠ ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) (haca : ∀ s, m ≠ ⟪pub "aca", ⟪pub "confirm", s⟫⟫)
    (hac : ∀ r s n, m ≠ ⟪pub "ac", ⟪r, s, n⟫⟫) :
    chanOk A B m tr :=
  ⟨hm.1, fun _ hle _ => Bytes.Publishable.mono_fast _ _ _ hle hm, g1_pubParts_of_pub hm,
    .inr ⟨fun R HX K AU e => absurd e (haia R HX K AU), fun s e => absurd e (haca s),
      fun r s n e => absurd e (hac r s n)⟩⟩

/-! ## Channels -/

theorem send_secure_ok : RuleInvF send_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.A σ.B σ.m))) (by simp [send_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.A σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
    intro c hc
    simp only [send_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem receive_secure_ok : RuleInvF receive_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.A σ.B σ.m))) (by simp [receive_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.A σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
    intro c hc
    simp only [receive_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem secureChannel_compromised_in_ok : RuleInvF secureChannel_compromised_in pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.x⟫)) (by simp [secureChannel_compromised_in])
  simp only [Prem.fact, stateInv_In] at h1
  have hx := tuple_args_publishable sig_known rfl h1 (by simp) σ.x (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [secureChannel_compromised_in]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_in, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact g1_revOk_other (g1_pubsc_ne _) (g1_pubsc_ne _) (g1_pubsc_ne _)
    · exact hx
  · intro c hc
    simp only [secureChannel_compromised_in, List.mem_singleton] at hc
    subst hc
    have hx' := pub_later hle hx
    exact ⟨hx'.1, fun tr'' hle' _ => pub_later hle' hx', g1_pubParts_of_pub hx',
      .inl ⟨⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_in])⟩, hx'⟩⟩⟩

theorem secureChannel_compromised_out_ok : RuleInvF secureChannel_compromised_out pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : chanOk σ.A σ.B σ.m tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_singleton] at ha
    subst ha
    exact g1_revOk_other (g1_pubsc_ne _) (g1_pubsc_ne _) (g1_pubsc_ne _)
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho
    subst ho
    exact h1.2.1 tr' hle ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_out])⟩⟩

/-! ## Initialisation -/

theorem init_servNet_ok : RuleInvF init_servNet pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_servNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [init_servNet, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact ⟨rfl, pub_label h0'.1 h0'.2.1⟩
  · intro o ho
    simp only [init_servNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_label h0'.1 h0'.2.1⟩⟩

theorem init_homeNet_ok : RuleInvF init_homeNet homeL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  simp only [homeL, ite_true, Nat.one_ne_zero, ite_false] at h0 h1
  have hk : hnKey (init_homeNet.idHN fr) (init_homeNet.sk_HN fr) :=
    ⟨tr.length - init_homeNet.nFresh + 0, (hpos 0 (by decide)).2, (hpos 1 (by decide)).2⟩
  refine ⟨by simp [eventInv_mkInstance, init_homeNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    have hsk : skOk (init_homeNet.sk_HN fr) tr' := ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩
    have hid : (init_homeNet.idHN fr).Publishable tr' := pub_label h1'.1 h1'.2.1
    intro c hc
    simp only [init_homeNet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hk, hsk, hid⟩
    · exact ⟨_, rfl, hk, hsk, hid⟩
  · intro o ho
    simp only [init_homeNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨pub_label h1'.1 h1'.2.1, ?_⟩
    rw [g1_hpk]
    exact pk_publishable h0'.1⟩

theorem add_subscription_ok : RuleInvF add_subscription subL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have hH := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [add_subscription])
  simp only [Prem.fact, stateInv_user] at hH
  have hH : hnKey σ.idHN σ.sk_HN ∧ skOk σ.sk_HN tr ∧ σ.idHN.Publishable tr := hH
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have h2 := hfr 2 (by decide)
  simp only [subL, ite_true, Nat.one_ne_zero, ite_false, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide] at h0 h1 h2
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
    rcases ha with rfl | rfl
    · exact ⟨⟨_, hp0, hlen.symm⟩, _, rfl⟩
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
    have hu : (union(pub "1", add_subscription.sqn_root fr)).Publishable tr' :=
      g1_union_pub (pub_publishable _ _) hsqn
    intro c hc
    simp only [add_subscription, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨hsub, ⟨h1'.1, h1'.2.1, h1'.2.2, (hpos 1 (by decide)).1⟩,
        ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩, hsqn, pub_later hle hH.2.2⟩
    · exact ⟨hu, pub_publishable _ _⟩
    · exact ⟨hu, pub_publishable _ _⟩⟩

/-! ## Reveals -/

theorem reveal_Ltk_Sym_ok : RuleInvF reveal_Ltk_Sym pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [reveal_Ltk_Sym])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have hrev : ∀ X, revOk X ⟪pub "k", σ.k⟫
      ((reveal_Ltk_Sym.actions σ fr).map LAction.user) tr.erase := by
    intro X
    refine ⟨fun k e => ?_, fun s e => absurd e (g1_pair_tag_ne (by decide) _ _),
      fun sk e => absurd e (g1_pair_tag_ne (by decide) _ _)⟩
    obtain ⟨-, rfl⟩ := g1_pair_inj e
    exact ⟨σ.supi, σ.idHN, σ.sqn_root, h1.1, by simp [reveal_Ltk_Sym], by simp [reveal_Ltk_Sym]⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_Ltk_Sym], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_Ltk_Sym, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrev _
    · exact hrev _
  · intro o ho
    simp only [reveal_Ltk_Sym, List.mem_singleton] at ho
    subst ho
    have hk := kOk_later hle h1.2.1
    refine g1_pub_of_corrupt hk.1 ?_
    rw [hk.2.1]
    exact ⟨tr.length, σ.supi, actionAt_of_loggedAt hlog (by simp [reveal_Ltk_Sym])⟩⟩

theorem reveal_Ltk_Sqn_ok : RuleInvF reveal_Ltk_Sqn pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
      (by simp [reveal_Ltk_Sqn])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
    have hrev : ∀ X acts, revOk X ⟪pub "sqn", σ.sqn_root⟫ acts tr.erase := fun X acts =>
      g1_revOk_other (fun k => g1_pair_tag_ne (by decide) _ _) (fun s => g1_pair_tag_ne (by decide) _ _)
        (fun sk => g1_pair_tag_ne (by decide) _ _)
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_Ltk_Sqn], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_Ltk_Sqn, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrev _ _
      · exact hrev _ _
    · intro o ho
      simp only [reveal_Ltk_Sqn, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2.2.2.1⟩

theorem reveal_Ltk_supi_ok : RuleInvF reveal_Ltk_supi pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [reveal_Ltk_supi])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have hrev : ∀ X, revOk X ⟪pub "supi", σ.supi⟫
      ((reveal_Ltk_supi.actions σ fr).map LAction.user) tr.erase := by
    intro X
    refine ⟨fun k e => absurd e (g1_pair_tag_ne (by decide) _ _), fun s e => ?_,
      fun sk e => absurd e (g1_pair_tag_ne (by decide) _ _)⟩
    obtain ⟨-, rfl⟩ := g1_pair_inj e
    exact ⟨σ.idHN, σ.k, σ.sqn_root, h1.1, by simp [reveal_Ltk_supi], by simp [reveal_Ltk_supi]⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_Ltk_supi], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_Ltk_supi, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrev _
    · exact hrev _
  · intro o ho
    simp only [reveal_Ltk_supi, List.mem_singleton] at ho
    subst ho
    have hs := supiOk_later hle h1.2.2.1
    refine g1_pub_of_corrupt hs.1 ?_
    rw [hs.2.1]
    exact .inl ⟨tr.length, σ.supi, actionAt_of_loggedAt hlog (by simp [reveal_Ltk_supi])⟩⟩

theorem reveal_sk_HN_ok : RuleInvF reveal_sk_HN pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [reveal_sk_HN])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : hnKey σ.idHN σ.sk_HN ∧ skOk σ.sk_HN tr ∧ σ.idHN.Publishable tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_sk_HN], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_sk_HN, List.mem_singleton] at ha
    subst ha
    refine ⟨fun k e => absurd e (g1_pair_tag_ne (by decide) _ _),
      fun s e => absurd e (g1_pair_tag_ne (by decide) _ _), fun sk e => ?_⟩
    obtain ⟨-, rfl⟩ := g1_pair_inj e
    exact h1.1
  · intro o ho
    simp only [reveal_sk_HN, List.mem_singleton] at ho
    subst ho
    have hs := skOk_later hle h1.2.1
    refine g1_pub_of_corrupt hs.1 ?_
    rw [hs.2.1]
    exact ⟨tr.length, σ.idHN, actionAt_of_loggedAt hlog (by simp [reveal_sk_HN])⟩⟩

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
    refine ⟨by simp [eventInv_mkInstance, ue_sqn_increase, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ue_sqn_increase]⟩⟩
    intro c hc
    simp only [ue_sqn_increase, List.mem_singleton] at hc
    subst hc
    exact ⟨g1_union_pub (pub_later hle h1.1) (pub_later hle h2), g1_union_pub (pub_later hle h1.2) (pub_later hle h2)⟩⟩

theorem hss_receive_authSync_ok : RuleInvF hss_receive_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
      (by simp [hss_receive_authSync])
    have h2 := hprems (Prem.linear (LFact.In union(σ.count, σ.dif))) (by simp [hss_receive_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h1
    have hdif := (g1_union_args_pub h2).2
    refine ⟨by simp [eventInv_mkInstance, hss_receive_authSync, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [hss_receive_authSync]⟩⟩
    intro c hc
    simp only [hss_receive_authSync, List.mem_singleton] at hc
    subst hc
    exact ⟨g1_union_pub (pub_later hle h1.1) (pub_later hle hdif), pub_later hle h2⟩⟩

theorem seaf_receive_syncFailure_send_authSync_ok : RuleInvF seaf_receive_syncFailure_send_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.HXRES_star σ.K_seaf))) (by simp [seaf_receive_syncFailure_send_authSync])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.SqnUEXorAKS, σ.MACS⟫))
      (by simp [seaf_receive_syncFailure_send_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have hR : σ.RAND.Publishable tr := h1.2.2.2.2.1
    have ha := tuple_args_publishable sig_known rfl h2 (by simp) σ.SqnUEXorAKS (by simp)
    have hb := tuple_args_publishable sig_known rfl h2 (by simp) σ.MACS (by simp)
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_syncFailure_send_authSync],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_syncFailure_send_authSync]⟩⟩
    intro c hc
    simp only [seaf_receive_syncFailure_send_authSync, List.mem_singleton] at hc
    subst hc
    have hm : (⟪pub "resync", σ.RAND, σ.SqnUEXorAKS, σ.MACS⟫ : Bytes).Publishable tr' := by
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, pub_later hle hR, pub_later hle ha, pub_later hle hb⟩
    exact g1_chanOk_of_pub hm (fun R HX K AU e => g1_tag_ne (by decide) e)
      (fun s e => g1_tag_ne (by decide) e) (fun r s n e => g1_tag_ne (by decide) e)⟩

/-! # From `AkaExportRulesG2.lean` -/

/-! ## Tuples -/

theorem g2_node_eq {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem g2_tup1 (x : Bytes) : tuple sig [x] = x := rfl

theorem g2_flat4 (a b c d : Bytes) : (⟪a, b, ⟪c, d⟫⟫ : Bytes) = ⟪a, b, c, d⟫ := rfl

set_option hygiene false in
/-- Refute an equation of tuples with different public tags. -/
macro "g2_refute" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons sig_known rfl, g2_tup1, g2_node_eq, List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

/-! ## Multisets with exclusive or (as in `AKASourcesProofs.lean`) -/

theorem g2_union2 (a b : Bytes) : union(a, b) = mkUnion [a, b] := by
  unfold Tamarin.app; simp [sig_multiset]

theorem g2_ugood_xorArgs {a : Bytes} (h : UGood a) : ∀ y ∈ xorArgs a, UGood y := by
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

theorem g2_ugood_mkXor {args : List Bytes} (h : ∀ a ∈ args, UGood a) : UGood (mkXor args) := by
  have hel : ∀ y ∈ (args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt), UGood y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).subset hy)
    exact g2_ugood_xorArgs (h a ha) y hya
  unfold mkXor
  generalize hc : xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt)) = c
  have hmem : ∀ y ∈ c, UGood y := fun y hy => hel y (mem_of_mem_xorCancel (by rw [hc]; exact hy))
  rcases c with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · exact .app "zero" [] (by decide) (by simp)
  · exact hmem x (by simp)
  · exact .app "xor" _ (by decide) hmem

theorem g2_hU : ∀ n, sig.hasSym "union" n = true → 2 ≤ n := by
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
theorem g2_normal_ugood {b : Bytes} (h : IsNormal sig b) : UGood b := by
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
      have h2 := g2_hU _ hs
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
        exact g2_ugood_mkXor ih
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

theorem g2_unionArgs_ne_nil {b : Bytes} (h : UGood b) : unionArgs b ≠ [] := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · intro he; rw [he] at hl; simp at hl

/-- The multiset union of two normal values is a union node. -/
theorem g2_union_node {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    ∃ L, union(a, b) = node "union" L := by
  have h1 := g2_unionArgs_ne_nil (g2_normal_ugood ha)
  have h2 := g2_unionArgs_ne_nil (g2_normal_ugood hb)
  have hl : 2 ≤ ([a, b].flatMap unionArgs).length := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have e1 : 0 < (unionArgs a).length := by cases hh : unionArgs a <;> simp_all
    have e2 : 0 < (unionArgs b).length := by cases hh : unionArgs b <;> simp_all
    omega
  rw [g2_union2]
  unfold mkUnion
  split
  · next x hx =>
    have := congrArg List.length hx
    rw [List.length_mergeSort, List.length_singleton] at this
    omega
  · exact ⟨_, rfl⟩

/-! ## Sums of two elements -/

/-- A sum of two distinct values that are their own only elements is a sum node with both. -/
theorem g2_mkXor2 {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ a ∈ L ∧ b ∈ L := by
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
    exact ⟨[x, y], rfl, hp.symm.subset (by simp), hp.symm.subset (by simp)⟩

/-- `SQN ⊕ AK` for a union `SQN` of two normal values is a sum node, not a pair, and holds the union. -/
theorem g2_xor_union {a b k R : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    notPair (xor(f5(k, R), union(a, b))) ∧ union(a, b) ∈ xorArgs (xor(f5(k, R), union(a, b))) := by
  obtain ⟨L, hL⟩ := g2_union_node ha hb
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have x2 : XAtom (union(a, b)) := by rw [hL]; exact xorArgs_node (by decide) (by decide)
  have hne : f5(k, R) ≠ union(a, b) := by
    rw [hf5, hL]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L', hL', -, hmem⟩ := g2_mkXor2 x1 x2 hne
  rw [xor2, hL']
  refine ⟨fun c d h => ?_, by rw [xorArgs_xor]; exact hmem⟩
  rw [hpair] at h
  exact absurd (node_inj h).1 (by decide)

/-- `g2_xor_union` with the sum written `SQN ⊕ AK`. -/
theorem g2_xor_union' {a b k R : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    notPair (xor(union(a, b), f5(k, R))) ∧ union(a, b) ∈ xorArgs (xor(union(a, b), f5(k, R))) := by
  obtain ⟨L, hL⟩ := g2_union_node ha hb
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have x2 : XAtom (union(a, b)) := by rw [hL]; exact xorArgs_node (by decide) (by decide)
  have hne : union(a, b) ≠ f5(k, R) := by
    rw [hf5, hL]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L', hL', hmem, -⟩ := g2_mkXor2 x2 x1 hne
  rw [xor2, hL']
  refine ⟨fun c d h => ?_, by rw [xorArgs_xor]; exact hmem⟩
  rw [hpair] at h
  exact absurd (node_inj h).1 (by decide)

/-! ## Subscriptions -/

/-- `j < length`, for an action of the trace. -/
theorem g2_actionAt_lt {tr : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt tr.erase j a) :
    j < tr.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  rw [Trace.length_erase] at this; omega

/-- **A SUPI subscribes to one home network**: the event of `Subscribe(supi, _)` is at the position after
    its fresh values, and has one `Subscribe`. -/
theorem g2_sub_unique {tr : ProofTrace} (htr : tr.Invariant) {supi idHN idHN' k sqn : Bytes}
    (h1 : subRel supi idHN k sqn tr.erase) (h2 : subAt tr.erase supi idHN') : idHN' = idHN := by
  obtain ⟨p, hs, -, -, ⟨ri, hri, hmem⟩⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hjl := g2_actionAt_lt hj
  obtain ⟨ri', hri', -, ⟨p', hs', hlen⟩, sqn', hacts⟩ := act_inv htr hj
  rw [Trace.length_prefix, Nat.min_eq_right (by omega)] at hlen
  have hpp : p' = p := freshAt_inj (hs'.symm.trans hs)
  subst hpp
  have hjp : j = p' + 3 := hlen
  subst hjp
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hmem
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, true_and, List.not_mem_nil, or_false,
    reduceCtorEq] at hmem
  exact hmem.symm

/-- **A known subscriber key was revealed by its SUPI.** -/
theorem g2_krev {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hp : k.Publishable tr) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2.1] at hc
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', ⟨p', hs', hk', -, -⟩, hm1, -⟩ := hrev.1 k rfl
  obtain ⟨p, hs, hk0, -, -⟩ := hsub
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  exact ⟨j, ri, hri, hm1⟩

/-- **The HSS that authenticated the key `k` of `supi`** (`f1`'s predicate) is `supi`'s home network. -/
theorem g2_hss {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (ha : hssAuth tr.erase k) :
    ∃ j, ActionAt tr.erase j
      (LAction.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", ⟪pub "supi", supi⟫⟫)) := by
  obtain ⟨j, idHN', supi', p', hs', hk', hsa, hR⟩ := ha
  have hsub' := hsub
  obtain ⟨p, hs, hk0, -, -⟩ := hsub'
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  have := g2_sub_unique htr hsub hsa
  subst this
  exact ⟨j, hR⟩

/-- **The HSS that ran with the subscriber of the key `k` on `sn`** (the label of `K_seaf`, `f1`'s predicate for
    `'SEAF'`) is `supi`'s home network. -/
theorem g2_hssSn {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn sn K : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (ha : hssSn k sn K tr.erase) :
    ∃ j, ActionAt tr.erase j
      (LAction.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", ⟪pub "snname", sn⟫⟫)) ∧
      ActionAt tr.erase j (.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", pub "K_seaf", K⟫)) := by
  obtain ⟨j, idHN', supi', p', hs', hk', hsa, hR⟩ := ha
  have hsub' := hsub
  obtain ⟨p, hs, hk0, -, -⟩ := hsub'
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  have := g2_sub_unique htr hsub hsa
  subst this
  exact ⟨j, hR⟩

/-- **A subscriber key with a corrupt label was revealed by its SUPI.** -/
theorem g2_krevC {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hc : (k.label tr).IsCorrupt tr.erase) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  rw [hk.2.1] at hc
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', ⟨p', hs', hk', -, -⟩, hm1, -⟩ := hrev.1 k rfl
  obtain ⟨p, hs, hk0, -, -⟩ := hsub
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  exact ⟨j, ri, hri, hm1⟩

/-- A UE's published `RES_star` is not a `K_seaf`, nor its inner derivation (`s` is not a pair). -/
theorem g2_noResPub {tr : ProofTrace} (htr : tr.Invariant) {k R sn s : Bytes} (hnp : notPair s) :
    ¬ resPub tr.erase (kseaf k R sn s) ∧ ¬ resPub tr.erase (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫)) := by
  have shape : ∀ r, resPub tr.erase r → ∃ k R sn, r = resStar k R sn := by
    rintro r ⟨j, a, b, hj⟩
    obtain ⟨ri, hri, -, hrun⟩ := act_inv htr hj
    obtain ⟨k, R, sn, -, -, -, e, -⟩ := hrun r rfl
    exact ⟨k, R, sn, e⟩
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨k', R', sn', e⟩ := shape _ hp
    have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h1 := this.1
    rw [hKDF, hpair] at h1
    exact absurd (node_inj h1).1 (by decide)
  · obtain ⟨k', R', sn', e⟩ := shape _ hp
    have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h2 := this.2
    rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h2
    have h3 := (node_inj h2).2
    simp only [List.cons.injEq, and_true] at h3
    exact hnp _ _ (by simpa [tuple] using h3.2)

/-! ## Publishable values -/

/-- A public key derivation (`f5`, `f1_star`, `f5_star`, `SHA256`) of values with the invariant. -/
theorem g2_pubkdf {c : String} (hc : c = "f5" ∨ c = "f1_star" ∨ c = "f5_star" ∨ c = "SHA256")
    {args : List Bytes} {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (node c args).Publishable tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl | rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl | rfl | rfl <;> decide
  refine ⟨(node_Invariant_kdf hrole hcr args tr).2 h, ?_⟩
  intro trL _ _
  rw [node_label_kdf hrole hcr]
  simp only [Label.isCorrupt_join]
  left
  change (kdfLab c args).IsCorrupt trL
  rw [kdfLab_pub hc]
  exact Label.isCorrupt_pub trL

/-- A key derivation of values with the invariant has the invariant. -/
theorem g2_kdf_inv {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4" ∨ c = "KDF") {args : List Bytes}
    {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (node c args).Invariant tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl | rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl | rfl | rfl <;> decide
  exact (node_Invariant_kdf hrole hcr args tr).2 h

theorem g2_pair_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (⟪a, b⟫ : Bytes).Invariant tr :=
  tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem g2_triple_inv {a b c : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hc : c.Invariant tr) : (⟪a, b, c⟫ : Bytes).Invariant tr :=
  tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption)

/-- `<CK, IK>` of values with the invariant. -/
theorem g2_ckik_inv {k R : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr) :
    (⟪f3(k, R), f4(k, R)⟫ : Bytes).Invariant tr := by
  have h2 : ∀ a ∈ [k, R], a.Invariant tr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption
  exact g2_pair_inv (by rw [hf3]; exact g2_kdf_inv (.inr (.inl rfl)) h2)
    (by rw [hf4]; exact g2_kdf_inv (.inr (.inr (.inl rfl))) h2)

theorem g2_snid_inv {sn : Bytes} {tr : ProofTrace} (h : sn.Invariant tr) : (snid sn).Invariant tr :=
  g2_pair_inv (pub_publishable "5G" tr).1 h

/-- `RES_star` of values with the invariant has the invariant. -/
theorem g2_resStar_inv {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) : (resStar k R sn).Invariant tr := by
  show (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫)).Invariant tr
  rw [hKDF]
  refine g2_kdf_inv (.inr (.inr (.inr rfl))) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · exact g2_ckik_inv hk hR
  · refine g2_triple_inv (g2_snid_inv hsn) ?_ hR
    rw [hf2]
    exact g2_kdf_inv (.inl rfl) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- `K_seaf` of values with the invariant has the invariant. -/
theorem g2_kseaf_inv {k R sn s : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) (hs : s.Invariant tr) : (kseaf k R sn s).Invariant tr := by
  show (KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn)).Invariant tr
  rw [hKDF, hKDF]
  refine g2_kdf_inv (.inr (.inr (.inr rfl))) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · refine g2_kdf_inv (.inr (.inr (.inr rfl))) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact g2_ckik_inv hk hR
    · exact g2_pair_inv (g2_snid_inv hsn) hs
  · exact g2_snid_inv hsn

/-- A `RES_star` that a UE published is publishable. -/
theorem g2_resStar_pub {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) (hp : resPub tr.erase (resStar k R sn)) : (resStar k R sn).Publishable tr := by
  refine ⟨g2_resStar_inv hk hR hsn, ?_⟩
  intro trL hle _
  have e : resStar k R sn = node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫] := hKDF _ _
  rw [e, node_label_kdf role_KDF (by decide)]
  simp only [Label.isCorrupt_join]
  left
  change (kdfLab "KDF" _).IsCorrupt trL
  rw [kdfLab_KDF]
  left
  rw [← e]
  exact resPub_later hle hp

/-! ## The obligations -/

theorem ue_send_attachReq_ok : RuleInvF ue_send_attachReq pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_send_attachReq])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.idHN σ.pk_HN))) (by simp [ue_send_attachReq])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  obtain ⟨sk, hpk, hhn, hsk, hid⟩ : ∃ sk, σ.pk_HN = pk(sk) ∧ hnKey σ.idHN sk ∧ skOk sk tr ∧ σ.idHN.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, ue_send_attachReq, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_send_attachReq, List.mem_singleton] at hc
    subst hc
    exact ltkOk_later hle h1
  · intro o ho
    simp only [ue_send_attachReq, List.mem_singleton] at ho
    subst ho
    show (⟪aenc(⟪σ.supi, ue_send_attachReq.R fr⟫, σ.pk_HN), σ.idHN⟫ : Bytes).Publishable tr'
    have h1' := ltkOk_later hle h1
    have hsk' := skOk_later hle hsk
    have h0 := lift3 hle (hfr 0 (by decide))
    have hl0 : (fr[0]).label tr' = Label.pub := by simpa [pubL] using h0.2.1
    have hR : (ue_send_attachReq.R fr).Publishable tr' := pub_label h0.1 hl0
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, pub_later hle hid⟩
    have haenc : aenc(⟪σ.supi, ue_send_attachReq.R fr⟫, σ.pk_HN) =
        node "aenc" [⟪σ.supi, ue_send_attachReq.R fr⟫, node "pk" [sk]] := by
      rw [hpk]
      rw [app_free sig_known rfl (by decide) (f := "pk"), app_free sig_known rfl (by decide) (f := "aenc")]
    rw [haenc]
    refine aenc_publishable (g2_pair_inv h1'.2.2.1.1 hR.1) hsk'.1
      (Bytes.wellFormed_of_invariant _ _ hsk'.1) (.inl ⟨?_, trivial⟩)
    -- the SUPI is as secret as its home network's key (and the random value public)
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, fun trL _ _ => ?_⟩
    · intro trL hle2 hc
      rw [hsk'.2.1] at hc
      rw [h1'.2.2.1.2.1]
      obtain ⟨p, -, -, -, hsub⟩ := h1'.1
      exact .inr (.inr ⟨σ.idHN, sk, ⟨p + 3, actionAt_later hle2 hsub⟩, hhn, hc⟩)
    · have := hR.2
      exact corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (by assumption) this)⟩


theorem ue_receive_authReq_fail_freshness_send_sync_failure_ok :
    RuleInvF ue_receive_authReq_fail_freshness_send_sync_failure pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(σ.SqnHSS, f5(σ.k, σ.RAND)), f1(σ.k, ⟪σ.SqnHSS, σ.RAND⟫)⟫, pub "5G", σ.idSN⟫))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h3 : (⟪σ.RAND, ⟪xor(σ.SqnHSS, f5(σ.k, σ.RAND)), f1(σ.k, ⟪σ.SqnHSS, σ.RAND⟫)⟫, ⟪pub "5G", σ.idSN⟫⟫ :
    Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  have hR := tuple_args_publishable sig_known rfl h3 (by simp) σ.RAND (by simp)
  refine ⟨by simp [eventInv_mkInstance, ue_receive_authReq_fail_freshness_send_sync_failure, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at hc
    subst hc
    exact ⟨pub_later hle h2.1, pub_later hle h2.2⟩
  · intro o ho
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at ho
    subst ho
    show (⟪xor(σ.SqnUE, f5_star(σ.k, σ.RAND)), f1_star(σ.k, ⟪σ.SqnUE, σ.RAND⟫)⟫ : Bytes).Publishable tr'
    have hk := inv_later' hle h1.2.1.1
    have hR' := pub_later hle hR
    have hS := pub_later hle h2.1
    have h2args : ∀ a ∈ [σ.k, σ.RAND], a.Invariant tr' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl)
      · exact hk
      · exact hR'.1
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · rw [xor2]
      refine mkXor_publishable ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hS
      · rw [hf5s]; exact g2_pubkdf (.inr (.inr (.inl rfl))) h2args
    · rw [hf1s]
      refine g2_pubkdf (.inr (.inl rfl)) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hk
      · exact g2_pair_inv hS.1 hR'.1⟩

theorem ue_receive_authReq_freshness_success_send_authResp_ok :
    RuleInvF ue_receive_authReq_freshness_success_send_authResp pubL := RuleInv.toF ⟨by
  intro σ hs fr tr hwf htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(f5(σ.k, σ.RAND), union(σ.SqnUE, σ.dif)),
    f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫, pub "5G", σ.idSN⟫))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In, mask_union] at h3
  have h3 : (⟪σ.RAND, ⟪xor(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫,
    ⟪pub "5G", σ.idSN⟫⟫ : Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  obtain ⟨-, -, -, -, -, hnSqn, -, -, hndif, -⟩ := hwf
  have hRAND := tuple_args_publishable sig_known rfl h3 (by simp) σ.RAND (by simp)
  have hsn := tuple_args_publishable sig_known rfl h3 (by simp) ⟪pub "5G", σ.idSN⟫ (by simp)
  have hidSN := tuple_args_publishable sig_known rfl hsn (by simp) σ.idSN (by simp)
  have hAM := tuple_args_publishable sig_known rfl h3 (by simp)
    ⟪xor(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫ (by simp)
  have hX := tuple_args_publishable sig_known rfl hAM (by simp) (xor(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)))
    (by simp)
  have hM := tuple_args_publishable sig_known rfl hAM (by simp) (f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫))
    (by simp)
  obtain ⟨hnp, hU⟩ := g2_xor_union' (k := σ.k) (R := σ.RAND) hnSqn hndif
  have hUp := xorArgs_publishable hX _ hU
  have hdif : σ.dif.Publishable tr := by
    rw [g2_union2] at hUp; exact mkUnion_args_publishable hUp _ (by simp)
  -- the MAC in `AUTN`: an HSS of the subscriber authenticated `k`, or `k` was revealed
  have hagr : (∃ j, ActionAt tr.erase j
        (LAction.user (Action.Running σ.idHN σ.supi ⟪pub "UE", pub "HSS", ⟪pub "supi", σ.supi⟫⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rw [hf1] at hM
    rcases mac_inv role_f1 (by decide) hM with h | h
    · exact .inl (g2_hss htr h1.1 (h.1 _ _ rfl).1)
    · exact .inr (g2_krev htr h1.1 h1.2.1 h)
  -- and the HSS's step logged `Src(RAND, AUTN)`
  have hsrc : (∃ j, ActionAt tr.erase j (LAction.user (Action.Src σ.RAND
        ⟪xor(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rw [hf1] at hM
    rcases mac_inv role_f1 (by decide) hM with h | h
    · exact .inl (h.1 _ _ rfl).2
    · exact .inr (g2_krev htr h1.1 h1.2.1 h)
  have hsnid : (snid σ.idSN).Publishable tr := hsn
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_receive_authReq_freshness_success_send_authResp, mask_union, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · -- `Running(supi, idSN, <'SEAF','UE','RES_star', RES_star>)`
      intro r hr
      have hr' : r = resStar σ.k σ.RAND σ.idSN := by
        simp only [tuple_cons sig_known rfl, g2_tup1, g2_node_eq, List.cons.injEq] at hr
        simp at hr
        exact hr.symm
      refine ⟨σ.k, σ.RAND, σ.idSN, σ.supi, σ.idHN, σ.sqn_root, hr', h1.1, ?_, ?_, ?_,
        union(σ.SqnUE, σ.dif), ?_, hsrc⟩
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union]
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union]
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union]
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union, kseaf, snid]
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · -- `Secret(<'UE', supi>, 'key', K_seaf)`
      refine ⟨fun h => absurd h (pub_ne (by decide)), fun _ => ⟨?_, .inr ⟨σ.k, σ.RAND, σ.idSN,
        xor(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), σ.supi, σ.idHN, σ.sqn_root, rfl, h1.1, h1.2.1,
        by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp],
        by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp], hsnid, hX, hnp⟩⟩,
        fun h => absurd h (pub_ne (by decide))⟩
      exact g2_kseaf_inv h1.2.1.1 hRAND.1 hidSN.1 hX.1
    · -- `Secret(<'UE', supi>, 'supi', supi)`
      exact ⟨fun h => absurd h (pub_ne (by decide)), fun h => absurd h (pub_ne (by decide)),
        fun _ => ⟨h1.2.2.1.1, .inr ⟨σ.idHN, σ.k, σ.sqn_root, h1.1, h1.2.2.1,
          by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp],
          by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩⟩⟩
    · -- `Secret(<'UE', supi>, 'k', k)`
      exact ⟨fun _ => ⟨σ.supi, σ.idHN, σ.sqn_root, h1.1,
          by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp], h1.2.1⟩,
        fun h => absurd h (pub_ne (by decide)), fun h => absurd h (pub_ne (by decide))⟩
    · -- `Commit(supi, idHN, <'UE','HSS','AUTN', AUTN>)`
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · -- `Commit(supi, idHN, <'UE','HSS','supi', supi>)`: the MAC
      refine ⟨fun x _ => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩
      · rcases hagr with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩
      · exfalso; rcases hx with h | h <;> g2_refute h
      · exfalso; g2_refute hy
      · exfalso; g2_refute hz
      · exfalso; g2_refute hw
      · exfalso; simp [ue_receive_authReq_freshness_success_send_authResp] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · trivial
    · trivial
    · trivial
  · intro c hc
    simp only [ue_receive_authReq_freshness_success_send_authResp, mask_union, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ltkOk_later hle h1, g2_kseaf_inv (inv_later' hle h1.2.1.1) (pub_later hle hRAND).1
        (pub_later hle hidSN).1 (pub_later hle hX).1, ueAuth_later (erase_later hle) hagr, σ.RAND, _, rfl, hnp⟩
    · refine ⟨pub_later hle hUp, ?_⟩
      rw [g2_union2]
      refine pub_later hle (mkUnion_publishable ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact h2.2
      · exact hdif
  · intro o ho
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_singleton] at ho
    subst ho
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    refine g2_resStar_pub (inv_later' hle h1.2.1.1) (pub_later hle hRAND).1 (pub_later hle hidSN).1
      ⟨j, σ.supi, σ.idSN, ?_⟩
    exact hj (Action.Running σ.supi σ.idSN ⟪pub "SEAF", pub "UE", ⟪pub "RES_star",
      resStar σ.k σ.RAND σ.idSN⟫⟫)
      (by simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, resStar, snid])⟩

theorem ue_key_confirmation_ok : RuleInvF ue_key_confirmation pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root σ.idSN σ.K_seaf)))
    (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr ∧ σ.K_seaf.Invariant tr ∧ ueAuth σ.supi σ.idHN σ.k tr.erase ∧
      ∃ R s, σ.K_seaf = kseaf σ.k R σ.idSN s ∧ notPair s := h1
  have h2 := hprems (Prem.linear (LFact.In f1(σ.K_seaf, pub "SEAF"))) (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_In] at h2
  have h2 : (f1(σ.K_seaf, pub "SEAF")).Publishable tr := h2
  -- the MAC `f1(K_seaf, 'SEAF')`: an HSS ran with the subscriber on `idSN`, or the key was revealed
  have hsn : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "snname", σ.idSN⟫⟫)) ∧
      ActionAt tr.erase j (.user (Action.Running σ.idHN σ.supi ⟪pub "UE", pub "HSS", pub "K_seaf", σ.K_seaf⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    obtain ⟨R, s, eK, hnp⟩ := h1.2.2.2
    rw [eK] at ⊢
    rw [hf1] at h2
    rcases mac_inv role_f1 (by decide) h2 with h | h
    · obtain ⟨k', R', sn', s', e, hS⟩ := h.2 rfl
      rw [eK] at e hS
      obtain ⟨rfl, -, rfl, -⟩ := kseaf_inj e
      exact .inl (g2_hssSn htr h1.1.1 hS)
    · have hc := corrupt_of_canFlow h.2
      rw [eK] at hc
      rcases kseaf_corrupt hc with ⟨-, hS⟩ | hp | hp | hkc
      · exact .inl (g2_hssSn htr h1.1.1 hS)
      · exact absurd hp (g2_noResPub htr hnp).1
      · exact absurd hp (g2_noResPub htr hnp).2
      · exact .inr (g2_krevC htr h1.1.1 h1.1.2.1 hkc)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [ue_key_confirmation], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_key_confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, fun _ _ => ?_⟩
      case refine_2 =>
        rcases hsn with ⟨j, -, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · g2_refute hv
    · -- `CommitConf(supi, idHN, <'UE','HSS','snname', idSN>)`: the MAC `f1(K_seaf, 'SEAF')`
      refine ⟨?_, fun _ e => by exfalso; g2_refute e⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v _ _ => ?_⟩
      · exfalso; rcases hx with h | h | h <;> g2_refute h
      · exfalso; rcases hx with h | h <;> g2_refute h
      · exfalso; g2_refute hy
      · exfalso; g2_refute hz
      · exfalso; g2_refute hw
      · rcases hsn with ⟨j, hj, -⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
    · -- `CommitConf(supi, idHN, <'UE','HSS','supi', supi>)`: the authentication of the earlier step
      refine ⟨?_, fun _ e => by exfalso; g2_refute e⟩
      refine ⟨fun x _ => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩
      · rcases h1.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
      · exfalso; rcases hx with h | h <;> g2_refute h
      · exfalso; g2_refute hy
      · exfalso; g2_refute hz
      · exfalso; g2_refute hw
      · exfalso; g2_refute hv
    · refine ⟨?_, fun _ e => by exfalso; g2_refute e⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · g2_refute hv
    · trivial
    · trivial
    · trivial
    · trivial
  · intro o ho
    simp only [ue_key_confirmation, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    exact mac_publishable role_f1 (by decide) (inv_later' hle h1.2.1) (pub_publishable "UE" tr').1
      (.inl ⟨fun s r h => absurd h.symm (pair_ne_pub _ _ _), fun h => absurd h (pub_ne (by decide))⟩)⟩

/-! # From `AkaExportRulesG3.lean` -/

/-! ## Helpers -/

/-- A publishable message whose tag is neither `aia` nor `aca` is a fine channel message (its parts are
    publishable). -/
theorem g3_chanOk_pub {A B m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr)
    (haia : ∀ R HX K AU, m ≠ ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) (haca : ∀ s, m ≠ ⟪pub "aca", ⟪pub "confirm", s⟫⟫)
    (hac : ∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → ∃ R K,
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running A B ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", K⟫⟫))) ∧
      (scRev tr.erase B ∨ aiaSrc R (SHA256(r, R)) K tr.erase)) :
    chanOk A B m tr := by
  refine ⟨hm.1, fun tr' hle _ => pub_later hle hm,
    ⟨fun r s n e => ?_, fun R HX K AU e => absurd e (haia R HX K AU), fun x e => ?_⟩,
    .inr ⟨fun R HX K AU e => absurd e (haia R HX K AU), fun s e => absurd e (haca s), hac⟩⟩
  · rw [e] at hm
    have h1 := tuple_args_publishable sig_known rfl hm (by simp) (⟪r, s, n⟫) (by simp)
    exact tuple_args_publishable sig_known rfl h1 (by simp) r (by simp)
  · rw [e] at hm
    exact tuple_args_publishable sig_known rfl hm (by simp) x (by simp)

/-- Tags differ: the heads of two tuples. -/
theorem g3_head_ne {s t : String} (h : s ≠ t) {b b' : Bytes} {r r' : List Bytes} :
    tuple sig (pub s :: b :: r) ≠ tuple sig (pub t :: b' :: r') :=
  fun e => pub_ne h (tuple_head e)

/-- Second components differ. -/
theorem g3_second_ne {s t : String} (h : s ≠ t) {a a' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ []) :
    tuple sig (a :: pub s :: r) ≠ tuple sig (a' :: pub t :: r') :=
  fun e => pub_ne h (tuple_12 hr hr' e).2

/-- Third components differ. -/
theorem g3_third_ne {s t : String} (h : s ≠ t) {a b a' b' c c' : Bytes} :
    (⟪a, b, pub s, c⟫ : Bytes) ≠ ⟪a', b', pub t, c'⟫ :=
  fun e => pub_ne h (tuple_third (r := [c]) (r' := [c']) (by simp) (by simp) e)

/-- `Running` of a tag other than `<'SEAF','UE','RES_star', _>`. -/
theorem g3_runOk_head {s : String} (h : s ≠ "SEAF") {b x y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪pub s, b, x, y⟫ acts tr :=
  fun _ e => absurd e (g3_head_ne h)

theorem g3_runOk_second {s : String} (h : s ≠ "UE") {a x y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪a, pub s, x, y⟫ acts tr :=
  fun _ e => absurd e (g3_second_ne h (by simp) (by simp))

/-- A commit `<'SEAF', t, …>` is not one of the UE/HSS commits that `commitOk` speaks of. -/
theorem g3_commit_ueHss {b x y z : Bytes} :
    ¬ ((⟪pub "SEAF", b, x, y⟫ : Bytes) = ⟪pub "HSS", pub "UE", ⟪pub "snname", z⟫⟫ ∨
      (⟪pub "SEAF", b, x, y⟫ : Bytes) = ⟪pub "HSS", pub "UE", ⟪pub "supi", z⟫⟫ ∨
      (⟪pub "SEAF", b, x, y⟫ : Bytes) = ⟪pub "UE", pub "HSS", ⟪pub "supi", z⟫⟫) := by
  rintro (e | e | e) <;> exact absurd e (g3_head_ne (by decide))

/-- A commit `<'SEAF','UE', …>` is not a `<'SEAF','HSS', …>` commit. -/
theorem g3_commit_seafUe {x y z : Bytes} :
    ¬ ((⟪pub "SEAF", pub "UE", x, y⟫ : Bytes) = ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", z⟫⟫ ∨
      (⟪pub "SEAF", pub "UE", x, y⟫ : Bytes) = ⟪pub "SEAF", pub "HSS", ⟪pub "supi", z⟫⟫) := by
  rintro (e | e) <;> exact absurd e (g3_second_ne (by decide) (by simp) (by simp))

/-- `commitOk` of a `<'SEAF','UE', x, y>` commit of the SEAF with the UE `b`: from the UE's
    `Running(b, a, <'SEAF','UE','supi', b>)`, a reveal of a key or a compromise of channels of an honest party
    of the event (`y = b` for the `supi` commit). -/
theorem g3_commitOk_seafUe {a b x y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (hu : (∃ j, ActionAt tr j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "UE", pub "supi", b⟫))) ∨
      kRevH acts tr ∨ scRevH acts tr) (hx : x = pub "supi" → y = b) :
    commitOk a b ⟪pub "SEAF", pub "UE", x, y⟫ acts tr := by
  refine ⟨fun _ h => absurd h g3_commit_ueHss, fun _ h => absurd h g3_commit_seafUe, fun y' hy => ?_,
    fun _ h => absurd h (g3_head_ne (by decide)), fun _ h => absurd h (g3_head_ne (by decide)),
    fun _ h _ => absurd h (g3_head_ne (by decide))⟩
  have e : [pub "SEAF", pub "UE", ⟪x, y⟫] = [pub "SEAF", pub "UE", y'] :=
    tuple_inj sig_known rfl (by simp)
      (show tuple sig [pub "SEAF", pub "UE", ⟪x, y⟫] = tuple sig [pub "SEAF", pub "UE", y'] from hy)
  simp only [List.cons.injEq, and_true, true_and] at e
  subst e
  rcases hu with ⟨j, hj⟩ | hu
  · refine .inl ⟨fun z hz => ?_, _, j, hj⟩
    have hxz := tuple_inj sig_known rfl (by simp)
      (show tuple sig [x, y] = tuple sig [pub "supi", z] from hz)
    simp only [List.cons.injEq, and_true] at hxz
    obtain ⟨rfl, -⟩ := hxz
    obtain rfl := hx rfl
    exact ⟨j, hj⟩
  · exact .inr hu

/-- `commitOk` of a `<'SEAF','HSS', l, v>` commit, from `Running(b, a, t)` or a compromise of an honest
    party's channels. -/
theorem g3_commitOk_seafHss {a b l v : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "HSS", l, v⟫))) ∨ scRevH acts tr) :
    commitOk a b ⟪pub "SEAF", pub "HSS", l, v⟫ acts tr :=
  ⟨fun _ h' => absurd h' g3_commit_ueHss, fun _ _ => h,
    fun _ h' => absurd h' (g3_second_ne (by decide) (by simp) (by simp)), fun _ h' => absurd h' (g3_head_ne (by decide)),
    fun _ h' => absurd h' (g3_head_ne (by decide)), fun _ h' _ => absurd h' (g3_head_ne (by decide))⟩

/-! ## The obligations -/

theorem seaf_receive_attachReq_send_air_ok : RuleInvF seaf_receive_attachReq_send_air pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.SEAF σ.idSN σ.SNID))) (by simp [seaf_receive_attachReq_send_air])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.conc_supi, σ.idHN⟫)) (by simp [seaf_receive_attachReq_send_air])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.SNID = snid σ.idSN ∧ σ.idSN.Publishable tr := h1
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_attachReq_send_air, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_attachReq_send_air]⟩⟩
    have hcs := pub_later hle (tuple_args_publishable sig_known rfl h2 (by simp) σ.conc_supi (by simp))
    have hhn := pub_later hle (tuple_args_publishable sig_known rfl h2 (by simp) σ.idHN (by simp))
    have hsn := pub_later hle h1.2
    have hsnid : σ.SNID.Publishable tr' := by
      rw [h1.1]; exact tuple_pub (by simp) (by simp [pub_publishable, hsn])
    intro c hc
    simp only [seaf_receive_attachReq_send_air, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1.1, hsn, hcs, hhn⟩
    · have hm : (⟪pub "air", ⟪σ.conc_supi, σ.idHN⟫, σ.SNID⟫ : Bytes).Publishable tr' :=
        tuple_pub (by simp) (by simp [pub_publishable, hsnid, pub_later hle h2])
      exact g3_chanOk_pub hm (fun _ _ _ _ => g3_head_ne (by decide)) (fun _ => g3_head_ne (by decide))
        (fun _ _ _ e => absurd e (g3_head_ne (by decide)))⟩

theorem seaf_receive_aia_send_authReq_ok : RuleInvF seaf_receive_aia_send_authReq pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN)))
      (by simp [seaf_receive_aia_send_authReq])
    have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.idHN σ.idSN
      ⟪pub "aia", σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫))) (by simp [seaf_receive_aia_send_authReq])
    simp only [Prem.fact, stateInv_user] at h1 h2
    obtain ⟨e1, h11, h12, h13⟩ := h1
    have h2 : chanOk σ.idHN σ.idSN ⟪pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫⟫ tr := h2
    obtain ⟨hR, hAU⟩ := h2.2.2.1.2.1 _ _ _ _ rfl
    have hi := tuple_args_Invariant sig_known rfl (xs := [pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫]) h2.1
      (⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫) (by simp)
    have hHX := tuple_args_Invariant sig_known rfl (xs := [σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN]) hi σ.HXRES_star
      (by simp)
    have hK := tuple_args_Invariant sig_known rfl (xs := [σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN]) hi σ.K_seaf
      (by simp)
    have haia : aiaOk σ.idSN σ.idHN σ.K_seaf tr := by
      refine ⟨hK, h2.2.2.2.imp (fun ⟨hr, hp⟩ => ⟨hr, ?_⟩) (fun hh => (hh.1 _ _ _ _ rfl).1)⟩
      have h4 := tuple_args_publishable sig_known rfl (xs := [pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫])
        hp (by simp) ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫ (by simp)
      exact tuple_args_publishable sig_known rfl (xs := [σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN]) h4 (by simp)
        σ.K_seaf (by simp)
    have hsrc : scRev tr.erase σ.idHN ∨ aiaSrc σ.RAND σ.HXRES_star σ.K_seaf tr.erase :=
      h2.2.2.2.imp (·.1) (fun hh => (hh.1 _ _ _ _ rfl).2)
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aia_send_authReq, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact g3_runOk_head (by decide)
    · intro c hc
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at hc
      subst hc
      obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
      exact ⟨e1, pub_later hle h11, pub_later hle h12, pub_later hle h13, pub_later hle hR, inv_later' hle hHX,
        aiaOk_later hle haia, ⟨j, hj _ (by simp [seaf_receive_aia_send_authReq, printed_flat])⟩,
        hsrc.imp (scRev_later (erase_later hle)) (aiaSrc_later (erase_later hle))⟩
    · intro o ho
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at ho
      subst ho
      have hsnid : σ.SNID.Publishable tr' := by
        rw [e1]; exact tuple_pub (by simp) (by simp [pub_publishable, pub_later hle h11])
      exact tuple_pub (by simp) (by simp [pub_later hle hR, pub_later hle hAU, hsnid])⟩

theorem seaf_receive_authResp_send_ac_ok : RuleInvF seaf_receive_authResp_send_ac pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      SHA256(σ.RES_star, σ.RAND) σ.K_seaf))) (by simp [seaf_receive_authResp_send_ac])
    have h2 := hprems (Prem.linear (LFact.In σ.RES_star)) (by simp [seaf_receive_authResp_send_ac])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨e1, h11, h12, h13, h14, -, h16, ⟨jK, hjK⟩, hsrc⟩ := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_authResp_send_ac]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_authResp_send_ac, List.mem_singleton] at ha
      subst ha
      exact g3_runOk_head (by decide)
    · intro c hc
      simp only [seaf_receive_authResp_send_ac, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨e1, pub_later hle h11, pub_later hle h12, pub_later hle h13, pub_later hle h14, pub_later hle h2,
          aiaOk_later hle h16⟩
      · have hsnid : σ.SNID.Publishable tr' := by
          rw [e1]; exact tuple_pub (by simp) (by simp [pub_publishable, pub_later hle h11])
        have hm : (⟪pub "ac", σ.RES_star, ⟪σ.conc_supi, σ.idHN⟫, σ.SNID⟫ : Bytes).Publishable tr' :=
          tuple_pub (by simp) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨pub_publishable _ _, pub_later hle h2,
              tuple_pub (by simp) (by simp [pub_later hle h12, pub_later hle h13]), hsnid⟩)
        refine g3_chanOk_pub hm (fun _ _ _ _ => g3_head_ne (by decide)) (fun _ => g3_head_ne (by decide))
          (fun r s n e => ?_)
        have e' : (⟪pub "ac", σ.RES_star, ⟪σ.conc_supi, σ.idHN⟫, σ.SNID⟫ : Bytes) = ⟪pub "ac", r, s, n⟫ := e
        obtain ⟨-, rfl, -, -⟩ := tuple4_inj e'
        exact ⟨σ.RAND, σ.K_seaf, ⟨jK, actionAt_later (erase_later hle) hjK⟩,
          hsrc.imp (scRev_later (erase_later hle)) (aiaSrc_later (erase_later hle))⟩⟩

theorem seaf_receive_aca_ok : RuleInvF seaf_receive_aca pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SEAF σ.tid σ.idSN ⟪pub "5G", σ.idSN⟫ σ.conc_supi σ.idHN
      σ.RAND σ.RES_star σ.K_seaf))) (by simp [seaf_receive_aca])
    have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.idHN σ.idSN ⟪pub "aca", pub "confirm", σ.supi⟫)))
      (by simp [seaf_receive_aca])
    simp only [Prem.fact, stateInv_user] at h1 h2
    obtain ⟨-, -, -, -, -, -, haia⟩ := h1
    have h2 : chanOk σ.idHN σ.idSN ⟪pub "aca", ⟪pub "confirm", σ.supi⟫⟫ tr := h2
    -- the SUPI that the SEAF received
    have haca : acaOk σ.idSN σ.idHN σ.supi tr := by
      refine ⟨?_, h2.2.2.2.imp (·.1) (fun hh => hh.2.1 σ.supi rfl)⟩
      have hi := tuple_args_Invariant sig_known rfl (xs := [pub "aca", ⟪pub "confirm", σ.supi⟫]) h2.1
        (⟪pub "confirm", σ.supi⟫) (by simp)
      exact tuple_args_Invariant sig_known rfl (xs := [pub "confirm", σ.supi]) hi σ.supi (by simp)
    have hH : honestIn σ.idHN ((seaf_receive_aca.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_receive_aca]
    have hS : honestIn σ.supi ((seaf_receive_aca.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_receive_aca]
    have hN : honestIn σ.idSN ((seaf_receive_aca.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_receive_aca]
    -- the agreements on `K_seaf` and the SUPI with the HSS
    have hK : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "K_seaf", σ.K_seaf⟫))) ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haia.2 with ⟨hr, -⟩ | hk
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl hk.1
    have hU : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "supi", σ.supi⟫))) ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ha
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl ha.1
    -- the agreement with the UE on the SUPI (the HSS's confirmation)
    have hUE : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.supi σ.idSN
        ⟪pub "SEAF", pub "UE", pub "supi", σ.supi⟫))) ∨
        kRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ⟨-, -, hu⟩
      · exact .inr (.inr ⟨σ.idHN, hr, hH⟩)
      · rcases hu with ⟨j, hj⟩ | ⟨j, k, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr (.inl ⟨σ.supi, k, j, hj, hS⟩)
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact g3_runOk_head (by decide)
      · exact g3_runOk_head (by decide)
      · -- `Secret(<'SEAF', idSN>, 'key', K_seaf)`
        refine ⟨fun e => absurd e (pub_ne (by decide)), fun _ => ⟨haia.1, ?_⟩, fun e => absurd e (pub_ne (by decide))⟩
        rcases haia.2 with ⟨hr, -⟩ | ⟨-, k, R, s, supi, sqn, e, hsub, hk, hsnid, hs, hnp, -⟩
        · exact .inl ⟨σ.idHN, hr, hH⟩
        · exact .inr ⟨k, R, σ.idSN, s, supi, σ.idHN, sqn, e, hsub, hk, hN, hH, hsnid, hs, hnp⟩
      · -- `Secret(<'SEAF', idSN>, 'supi', supi)`
        refine ⟨fun e => absurd e (pub_ne (by decide)), fun e => absurd e (pub_ne (by decide)), fun _ => ⟨haca.1, ?_⟩⟩
        rcases haca.2 with hr | ⟨-, ⟨k, sqn, hsub, hsupi⟩, -⟩
        · exact .inl ⟨σ.idHN, hr⟩
        · exact .inr ⟨σ.idHN, k, sqn, hsub, hsupi, hS, hH⟩
      · exact g3_commitOk_seafHss hK
      · exact g3_commitOk_seafHss hU
      · refine ⟨fun _ h' => absurd h' g3_commit_ueHss, fun x h' => ?_,
          fun _ h' => absurd h' (g3_second_ne (by decide) (by simp) (by simp)), fun _ h' => absurd h' (g3_head_ne (by decide)),
          fun _ h' => absurd h' (g3_head_ne (by decide)), fun _ h' _ => absurd h' (g3_head_ne (by decide))⟩
        rcases h' with e | e <;> exact absurd e (g3_third_ne (by decide))
      · exact g3_commitOk_seafUe hUE (fun e => absurd e (pub_ne (by decide)))
      · exact g3_commitOk_seafUe hUE (fun _ => rfl)
      · exact g3_commitOk_seafUe hUE (fun e => absurd e (pub_ne (by decide)))
      · trivial
      · trivial
      · trivial
    · intro c hc
      simp only [seaf_receive_aca, List.mem_singleton] at hc
      subst hc
      exact ⟨aiaOk_later hle haia, acaOk_later hle haca⟩
    · intro o ho
      simp only [seaf_receive_aca, List.mem_singleton] at ho
      subst ho
      rw [hf1]
      refine mac_publishable role_f1 (by decide) (inv_later' hle haia.1) (pub_publishable "SEAF" tr').1 ?_
      rcases haia.2 with ⟨-, hp⟩ | ⟨-, k, R, s, supi, sqn, e, hsub, -, -, -, -, j, hj, hjK⟩
      · exact .inr (pub_later hle hp)
      · refine .inl ⟨fun a b e' => absurd e'.symm (pair_ne_pub _ _ _), fun _ => ⟨k, R, σ.idSN, s, e, ?_⟩⟩
        obtain ⟨p, e1, e2, -, hsa⟩ := hsub
        exact ⟨j, σ.idHN, supi, p, e1, e2, ⟨p + 3, actionAt_later (erase_later hle) hsa⟩,
          actionAt_later (erase_later hle) hj, actionAt_later (erase_later hle) hjK⟩⟩

theorem seaf_key_confirmation_check_ok : RuleInvF seaf_key_confirmation_check pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.RES_star σ.K_seaf σ.supi))) (by simp [seaf_key_confirmation_check])
    simp only [Prem.fact, stateInv_user] at h1
    obtain ⟨haia, haca⟩ := h1
    have hH : honestIn σ.idHN ((seaf_key_confirmation_check.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_key_confirmation_check]
    have hS : honestIn σ.supi ((seaf_key_confirmation_check.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_key_confirmation_check]
    have hUE : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.supi σ.idSN
        ⟪pub "SEAF", pub "UE", pub "supi", σ.supi⟫))) ∨
        kRevH ((seaf_key_confirmation_check.actions σ fr).map LAction.user) tr.erase ∨
        scRevH ((seaf_key_confirmation_check.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ⟨-, -, hu⟩
      · exact .inr (.inr ⟨σ.idHN, hr, hH⟩)
      · rcases hu with ⟨j, hj⟩ | ⟨j, k, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr (.inl ⟨σ.supi, k, j, hj, hS⟩)
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [seaf_key_confirmation_check], by simp [seaf_key_confirmation_check]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [seaf_key_confirmation_check, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨g3_commitOk_seafHss ?_, fun _ e => absurd e (g3_head_ne (by decide))⟩
      rcases haia.2 with ⟨hr, -⟩ | hk
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl hk.1
    · refine ⟨g3_commitOk_seafHss ?_, fun _ e => absurd e (g3_head_ne (by decide))⟩
      rcases haca.2 with hr | ha
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl ha.1
    · exact ⟨g3_commitOk_seafUe hUE (fun e => absurd e (pub_ne (by decide))), fun _ e => absurd e (g3_head_ne (by decide))⟩
    · exact ⟨g3_commitOk_seafUe hUE (fun _ => rfl), fun _ e => absurd e (g3_head_ne (by decide))⟩
    · trivial
    · trivial
    · trivial
    · trivial⟩

/-! # From `AkaExportRulesG4.lean` -/

/-! ## Helpers -/

/-- Two subscriptions with one key have one SUPI (positions). -/
theorem g4_subRel_supi {s s' h h' k q q' : Bytes} {tr tr' : ExecTrace} (h1 : subRel s h k q tr)
    (h2 : subRel s' h' k q' tr') : s = s' := by
  obtain ⟨p, rfl, e1, -, -⟩ := h1
  obtain ⟨p', rfl, e2, -, -⟩ := h2
  have := freshAt_inj (e1.symm.trans e2)
  rw [show p = p' by omega]

/-- The event of a `Subscribe` has one `Subscribe`. -/
theorem g4_sub_unique {tr : ProofTrace} (htr : tr.Invariant) {s h h' : Bytes} {i : Nat}
    (h1 : ActionAt tr.erase i (LAction.user (Action.Subscribe s h)))
    (h2 : ActionAt tr.erase i (LAction.user (Action.Subscribe s h'))) : h = h' := by
  obtain ⟨ri, hri, -, hinv⟩ := act_inv htr h1
  obtain ⟨ri', hri', hm'⟩ := h2
  obtain rfl := eventLoggedAt_unique hri hri'
  obtain ⟨-, sqn, hacts⟩ := hinv
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

/-- Two subscriptions with one key, in one trace: one SUPI and one home network. -/
theorem g4_subRel_same {tr : ProofTrace} (htr : tr.Invariant) {s s' h h' k q q' : Bytes}
    (h1 : subRel s h k q tr.erase) (h2 : subRel s' h' k q' tr.erase) : s = s' ∧ h = h' := by
  obtain ⟨p, rfl, e1, -, a1⟩ := h1
  obtain ⟨p', rfl, e2, -, a2⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (e1.symm.trans e2); omega
  exact ⟨rfl, g4_sub_unique htr a1 a2⟩

theorem g4_subRel_up {tr : ProofTrace} {j : Nat} {s h k q : Bytes} (h1 : subRel s h k q (tr.prefix j).erase) :
    subRel s h k q tr.erase := subRel_later (prefix_erase_le tr j) h1

/-- `RES_star` determines its key, `RAND` and serving network. -/
theorem g4_resStar_inj {k R sn k' R' sn' : Bytes} (e : resStar k R sn = resStar k' R' sn') :
    k = k' ∧ R = R' ∧ sn = sn' := by
  have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫] =
      node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
    rw [← hKDF, ← hKDF]; exact e
  have ea := (node_inj e').2
  simp only [List.cons.injEq, and_true] at ea
  have e1 := tuple_inj sig_known rfl (by simp) ea.1
  simp only [List.cons.injEq, and_true] at e1
  rw [hf3, hf3] at e1
  have e3 := (node_inj e1.1).2
  simp only [List.cons.injEq, and_true] at e3
  have e2 := tuple_inj sig_known rfl (by simp) ea.2
  simp only [List.cons.injEq, and_true] at e2
  have e4 := tuple_inj sig_known rfl (by simp) e2.1
  simp only [List.cons.injEq, and_true, true_and] at e4
  exact ⟨e3.1, e3.2, e4⟩

/-- **The HSS's agreement with a UE**: a publishable `RES_star` of a subscription's key was published by
    the UE of that subscription, with the HSS's serving network, or the key was revealed by its SUPI. -/
theorem g4_ue_agree {tr : ProofTrace} (htr : tr.Invariant) {idHN supi idSN k sqn RAND : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hp : (resStar k RAND idSN).Publishable tr) :
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "snname", idSN⟫⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "supi", supi⟫⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Running supi idSN ⟪pub "SEAF", pub "UE", ⟪pub "supi", supi⟫⟫)) ∧
      ∃ S, ActionAt tr.erase j (LAction.user (Action.Running supi idHN
          ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", kseaf k RAND idSN (xor(S, f5(k, RAND)))⟫⟫)) ∧
        ((∃ j1, ActionAt tr.erase j1
            (LAction.user (Action.Src RAND ⟪xor(S, f5(k, RAND)), f1(k, ⟪S, RAND⟫)⟫))) ∨
          ∃ j1, ActionAt tr.erase j1 (LAction.user (Action.Rev supi ⟪pub "k", k⟫)))) ∨
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  have hc := corrupt_of_canFlow hp.2
  rcases resStar_corrupt hc with ⟨j, a, b, hj⟩ | hkc
  · obtain ⟨ri, hri, -, hinv⟩ := act_inv htr hj
    have hinv : runOk _ ri.actions (tr.prefix j).erase := hinv
    obtain ⟨k', R', sn', supi', idHN', sqn', e, hsub', m1, m2, m3, S, m4, m5⟩ := hinv _ rfl
    obtain ⟨rfl, rfl, rfl⟩ := g4_resStar_inj e
    obtain ⟨rfl, rfl⟩ := g4_subRel_same htr hsub (g4_subRel_up hsub')
    have hup := Trace.erase.mono _ _ (Trace.prefix_le tr j)
    exact .inl ⟨j, ⟨ri, hri, m1⟩, ⟨ri, hri, m2⟩, ⟨ri, hri, m3⟩, S, ⟨ri, hri, m4⟩,
      m5.imp (fun ⟨j1, h⟩ => ⟨j1, actionAt_later hup h⟩) (fun ⟨j1, h⟩ => ⟨j1, actionAt_later hup h⟩)⟩
  · rw [hk.2.1] at hkc
    obtain ⟨j, X, hj⟩ := hkc
    obtain ⟨ri, hri, -, hinv⟩ := act_inv htr hj
    have hinv : revOk X _ ri.actions (tr.prefix j).erase := hinv
    obtain ⟨supi', idHN', sqn', hsub', m1, -⟩ := hinv.1 k rfl
    obtain rfl := g4_subRel_supi hsub' hsub
    exact .inr ⟨j, ri, hri, m1⟩

theorem g4_ne_k_key : pub "key" ≠ pub "k" := pub_ne (by decide)
theorem g4_ne_k_supi : pub "supi" ≠ pub "k" := pub_ne (by decide)
theorem g4_ne_key_supi : pub "supi" ≠ pub "key" := pub_ne (by decide)

/-- Flat printed tags against the nested tags of the setup. -/
theorem g4_tag_ne {a b c a' b' c' : String} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') (x y : Bytes) :
    (⟪pub a, pub b, pub c, x⟫ : Bytes) ≠ ⟪pub a', pub b', ⟪pub c', y⟫⟫ := by
  intro e
  have e' : (⟪pub a, pub b, pub c, x⟫ : Bytes) = ⟪pub a', pub b', pub c', y⟫ := e
  obtain ⟨e1, e2, e3, -⟩ := tuple4_inj e'
  rcases h with h | h | h
  · exact h (pub_inj e1)
  · exact h (pub_inj e2)
  · exact h (pub_inj e3)

/-- A publishable value from a corrupt label. -/
theorem g4_pub_of_corrupt {x : Bytes} {tr : ProofTrace} {L : Label} (hi : x.Invariant tr) (hl : x.label tr = L)
    (hc : L.IsCorrupt tr.erase) : x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun tr3 hle3 _ => L.isCorrupt_mono _ _ hle3 hc⟩

theorem g4_kdf_inv {c : String} (hc : AppRoles.role c = some .kdf) (hcr : c ∉ reserved) {a b : Bytes}
    {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) : (node c [a, b]).Invariant tr := by
  refine (node_Invariant_kdf hc hcr _ _).2 ?_
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem g4_f5_pub {k R : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr) :
    (f5(k, R)).Publishable tr := by
  rw [hf5]
  refine g4_pub_of_corrupt (g4_kdf_inv role_f5 (by decide) hk hR) rfl ?_
  rw [node_label_kdf role_f5 (by decide)]
  change ((kdfLab "f5" _).join _).IsCorrupt _
  rw [kdfLab_pub (.inl rfl)]
  simp only [Label.isCorrupt_join]
  exact .inl (Label.isCorrupt_pub _)

theorem g4_xor_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xor(a, b)).Publishable tr := by
  rw [xor2]
  exact mkXor_publishable (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)

theorem g4_pair_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (⟪a, b⟫ : Bytes).Invariant tr :=
  tuple_Invariant sig_known rfl (by simp) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)

/-- The invariant of `K_seaf`. -/
theorem g4_kseaf_inv {k R sn s : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : (snid sn).Invariant tr) (hs : s.Invariant tr) : (kseaf k R sn s).Invariant tr := by
  show (KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn)).Invariant tr
  rw [hKDF, hKDF, hf3, hf4]
  exact g4_kdf_inv role_KDF (by decide)
    (g4_kdf_inv role_KDF (by decide) (g4_pair_inv (g4_kdf_inv role_f3 (by decide) hk hR)
      (g4_kdf_inv role_f4 (by decide) hk hR)) (g4_pair_inv hsn hs)) hsn

theorem g4_snid_pub {sn : Bytes} {tr : ProofTrace} (h : sn.Publishable tr) : (snid sn).Publishable tr :=
  tuple_pub (by simp) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact pub_publishable _ _
    · exact h)

/-- `commitOk` holds for a flat printed tag that none of its clauses names. -/
theorem g4_commit_flat {A B y : Bytes} {a b c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (h1 : (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "snname") ∧ (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "supi") ∧
      (a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h2 : (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "K_seaf") ∧ (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h3 : a ≠ "SEAF" ∨ b ≠ "UE") (h4 : a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "K_seaf")
    (h5 : a ≠ "HSS" ∨ b ≠ "SEAF" ∨ c ≠ "K_seaf") (h6 : a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "snname") :
    commitOk A B ⟪pub a, pub b, pub c, y⟫ acts tr := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun y' hy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx _ => ?_⟩ <;>
    exfalso
  · rcases hx with hx | hx | hx
    · exact g4_tag_ne h1.1 _ _ hx
    · exact g4_tag_ne h1.2.1 _ _ hx
    · exact g4_tag_ne h1.2.2 _ _ hx
  · rcases hx with hx | hx
    · exact g4_tag_ne h2.1 _ _ hx
    · exact g4_tag_ne h2.2 _ _ hx
  · rcases h3 with h | h
    · exact pub_ne h (tuple_head hy)
    · exact pub_ne h (tuple_12 (r := [pub c, y]) (r' := [y']) (by simp) (by simp) hy).2
  · exact g4_tag_ne h4 _ _ hx
  · exact g4_tag_ne h5 _ _ hx
  · exact g4_tag_ne h6 _ _ hx

/-- `commitOk` for a flat `<'HSS','UE', c, y>` tag whose agreement holds or whose key was revealed. -/
theorem g4_commit_hss_ue {A B y : Bytes} {c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (hc : c ≠ "K_seaf")
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running B A ⟪pub "HSS", pub "UE", pub c, y⟫))) ∨ kRevH acts tr) :
    commitOk A B ⟪pub "HSS", pub "UE", pub c, y⟫ acts tr := by
  refine ⟨fun x _ => h, fun x hx => ?_, fun y' hy => absurd (tuple_head hy) (pub_ne (by decide)),
    fun x hx => absurd hx (g4_tag_ne (.inr (.inr hc)) _ _), fun x hx => absurd hx (g4_tag_ne (.inr (.inl (by decide))) _ _),
    fun x hx _ => absurd (tuple_head hx) (pub_ne (by decide))⟩
  exfalso
  rcases hx with hx | hx
  · exact g4_tag_ne (.inl (by decide)) _ _ hx
  · exact g4_tag_ne (.inl (by decide)) _ _ hx

/-- `commitOk` for a nested tag that none of its clauses names. -/
theorem g4_commit_nest {A B y : Bytes} {a b c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (h1 : (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "snname") ∧ (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "supi") ∧
      (a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h2 : (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "K_seaf") ∧ (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h3 : a ≠ "SEAF" ∨ b ≠ "UE") (h4 : a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "K_seaf")
    (h5 : a ≠ "HSS" ∨ b ≠ "SEAF" ∨ c ≠ "K_seaf") (h6 : a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "snname") :
    commitOk A B ⟪pub a, pub b, ⟪pub c, y⟫⟫ acts tr := g4_commit_flat (y := y) h1 h2 h3 h4 h5 h6

/-- `g4_commit_hss_ue` for a nested tag. -/
theorem g4_commit_hss_ue_nest {A B y : Bytes} {c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (hc : c ≠ "K_seaf")
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running B A ⟪pub "HSS", pub "UE", ⟪pub c, y⟫⟫))) ∨ kRevH acts tr) :
    commitOk A B ⟪pub "HSS", pub "UE", ⟪pub c, y⟫⟫ acts tr := g4_commit_hss_ue (y := y) hc h

/-- The value of a nested tag. -/
theorem g4_tag_val {a b c : String} {x y : Bytes}
    (h : (⟪pub a, pub b, ⟪pub c, x⟫⟫ : Bytes) = ⟪pub a, pub b, ⟪pub c, y⟫⟫) : x = y := by
  have e : (⟪pub a, pub b, pub c, x⟫ : Bytes) = ⟪pub a, pub b, pub c, y⟫ := h
  exact (tuple4_inj e).2.2.2

/-- Pairs are injective. -/
theorem g4_pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

theorem hss_receive_ac_send_aca_ok : RuleInvF hss_receive_ac_send_aca pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
  have h2 := hprems _ (List.getElem_mem (n := 1) (by simp [hss_receive_ac_send_aca]))
  simp only [hss_receive_ac_send_aca, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact, stateInv_user] at h1 h2
  have h1 : hssOk σ.idHN σ.supi σ.idSN (snid σ.idSN) σ.k σ.Sqn σ.XRES_star σ.RAND σ.sqn_root tr ∧
      σ.suci.Publishable tr := h1
  have h2 : chanOk σ.idSN σ.idHN ⟪pub "ac", ⟪σ.XRES_star, σ.suci, snid σ.idSN⟫⟫ tr := h2
  obtain ⟨⟨⟨hsub, hk, hsupi, hsqn, hhn⟩, -, hx, hR, hRf, hSqn, hsn, hnp, hrun, hsrcH⟩, hsuci⟩ := h1
  have hX : σ.XRES_star.Publishable tr := h2.2.2.1.1 _ _ _ rfl
  rw [hx] at hX
  have hsP : (xor(σ.Sqn, f5(σ.k, σ.RAND))).Publishable tr := g4_xor_pub hSqn (g4_f5_pub hk.1 hR.1)
  have hsnid := g4_snid_pub hsn
  have hKI := g4_kseaf_inv hk.1 hR.1 hsnid.1 hsP.1
  have agree := g4_ue_agree htr hsub hk hX
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [hss_receive_ac_send_aca]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [hss_receive_ac_send_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- HSS_End
    · trivial
    -- Secret key
    · refine ⟨fun h => absurd h g4_ne_k_key, fun _ => ⟨hKI, .inr ⟨σ.k, σ.RAND, σ.idSN, _, σ.supi, σ.idHN, σ.sqn_root,
        rfl, hsub, hk, by simp [honestIn, hss_receive_ac_send_aca], by simp [honestIn, hss_receive_ac_send_aca], hsnid, hsP, hnp⟩⟩, fun h => absurd h (Ne.symm g4_ne_key_supi)⟩
    -- Secret supi
    · exact ⟨fun h => absurd h g4_ne_k_supi, fun h => absurd h g4_ne_key_supi,
        fun _ => ⟨hsupi.1, .inr ⟨σ.idHN, σ.k, σ.sqn_root, hsub, hsupi, by simp [honestIn, hss_receive_ac_send_aca], by simp [honestIn, hss_receive_ac_send_aca]⟩⟩⟩
    -- Secret k
    · exact ⟨fun _ => ⟨σ.supi, σ.idHN, σ.sqn_root, hsub, by simp [honestIn, hss_receive_ac_send_aca], hk⟩,
        fun h => absurd h.symm g4_ne_k_key, fun h => absurd h.symm g4_ne_k_supi⟩
    -- Commit(idHN, idSN, <'HSS','SEAF','K_seaf', …>): the SEAF's `Running` on the `K_seaf` of the `aia` whose
    -- `RAND` its `ac` names, with that `aia`'s counter
    · refine ⟨fun x hz => ?_, fun x hz => ?_, fun y' hy => ?_,
        fun x hz => absurd hz (g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inr (.inl (by decide))) _ _),
        fun x hz => ?_,
        fun x hz _ => absurd hz (g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _)⟩
      · exfalso
        rcases hz with hz | hz | hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inr (.inl (by decide))) _ _ hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inr (.inl (by decide))) _ _ hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _ hz
      · exfalso
        rcases hz with hz | hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _ hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _ hz
      · exact absurd (tuple_head hy) (pub_ne (by decide))
      · obtain rfl := g4_tag_val hz
        obtain ⟨j2, hj2⟩ := hsrcH
        rcases h2.2.2.2 with ⟨hsc, -⟩ | hh
        · exact .inr ⟨σ.idSN, hsc, by simp [honestIn, hss_receive_ac_send_aca]⟩
        obtain ⟨R, K, ⟨j, hj⟩, hs⟩ := hh.2.2 _ _ _ rfl
        rcases hs with hsc | ⟨k, sn, Sqn', j1, eK, eH, hj1⟩
        · exact .inr ⟨σ.idHN, hsc, by simp [honestIn, hss_receive_ac_send_aca]⟩
        rw [hx, hSHA, hSHA] at eH
        have e1 := (node_inj eH).2
        simp only [List.cons.injEq, and_true] at e1
        obtain ⟨rfl, rfl, rfl⟩ := g4_resStar_inj e1
        subst eK
        exact .inl ⟨σ.k, σ.RAND, σ.idSN, σ.Sqn, Sqn', j, j1, j2, rfl, hj, hj1, hj2⟩
    · exact g4_commit_nest (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact g4_commit_nest (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Commit(idHN, supi, <'HSS','UE','K_seaf', …>): the UE's `K_seaf`, with the counter of the MAC it checked
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y' hy => ?_, fun x hx => ?_,
        fun x hx => absurd hx (g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inr (.inl (by decide))) _ _),
        fun x hx _ => absurd hx (g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _)⟩
      · exfalso
        rcases hx with hx | hx | hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inr (.inr (by decide))) _ _ hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inr (.inr (by decide))) _ _ hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _ hx
      · exfalso
        rcases hx with hx | hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _ hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _ hx
      · exact absurd (tuple_head hy) (pub_ne (by decide))
      · obtain rfl := g4_tag_val hx
        obtain ⟨j2, hj2⟩ := hsrcH
        rcases agree with ⟨j, -, -, -, S, hjK, ⟨j1, hj1⟩ | ⟨j1, hj1⟩⟩ | ⟨j, hj⟩
        · exact .inl ⟨σ.k, σ.RAND, σ.idSN, σ.Sqn, S, j, j1, j2, rfl, hjK, hj1, hj2⟩
        · exact .inr ⟨σ.supi, σ.k, j1, hj1, by simp [honestIn, hss_receive_ac_send_aca]⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','snname', idSN>)
    · refine g4_commit_hss_ue_nest (by decide) ?_
      rcases agree with ⟨j, hj1, -, -⟩ | ⟨j, hj⟩
      · exact .inl ⟨j, hj1⟩
      · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','supi', supi>)
    · refine g4_commit_hss_ue_nest (by decide) ?_
      rcases agree with ⟨j, -, hj2, -⟩ | ⟨j, hj⟩
      · exact .inl ⟨j, hj2⟩
      · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','RAND', RAND>)
    · exact g4_commit_nest (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Honest
    · trivial
    · trivial
    · trivial
  · intro c hc
    simp only [hss_receive_ac_send_aca, List.mem_singleton] at hc
    subst hc
    have hsupi' := supiOk_later hle hsupi
    show chanOk σ.idHN σ.idSN ⟪pub "aca", pub "confirm", σ.supi⟫ tr'
    refine ⟨tuple_Invariant sig_known rfl (by simp) ?_, fun tr'' hle' hsc => ?_,
      ⟨fun r s n e => ?_, fun R HX K AU e => ?_, fun x e => ?_⟩,
      .inr ⟨fun R HX K AU e => ?_, fun s e => ?_, fun r s n e => absurd (pub_inj (tuple_head e)) (by decide)⟩⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (pub_publishable _ _).1
      · exact (pub_publishable _ _).1
      · exact hsupi'.1
    · have hs'' := supiOk_later hle' hsupi'
      refine tuple_pub (by simp) ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact pub_publishable _ _
      · exact pub_publishable _ _
      · exact g4_pub_of_corrupt hs''.1 hs''.2.1 (.inr (.inl ⟨_, hsc⟩))
    · exact absurd (pub_inj (tuple_head e)) (by decide)
    · exact absurd (pub_inj (tuple_head e)) (by decide)
    · exact absurd (pub_inj (tuple_head (r := [σ.supi]) (r' := []) e)) (by decide)
    · exact absurd (pub_inj (tuple_head e)) (by decide)
    · have e' : (⟪pub "aca", pub "confirm", σ.supi⟫ : Bytes) = ⟪pub "aca", pub "confirm", s⟫ := e
      have e3 := tuple_inj sig_known rfl (by simp) e'
      simp only [List.cons.injEq, and_true, true_and] at e3
      subst e3
      obtain ⟨j, hj⟩ := hrun
      refine ⟨⟨j, actionAt_later (erase_later hle) hj⟩, ⟨σ.k, σ.sqn_root, subRel_later (erase_later hle) hsub, hsupi'⟩,
        ueAgrS_later (erase_later hle) ?_⟩
      rcases agree with ⟨j', -, -, hj3, -⟩ | ⟨j', hj'⟩
      · exact .inl ⟨j', hj3⟩
      · exact .inr ⟨j', σ.k, hj'⟩⟩

/-! ## `hss_receive_air_send_aia` -/

theorem g4_union2 (a b : Bytes) : union(a, b) = mkUnion [a, b] := by
  unfold Tamarin.app; simp [sig_multiset]

theorem g4_view_pub (s : String) : (pub s).view? AppF = none := bytes_disjoint.app_lit _

/-- `'1' + y` is `'1'` or a union node. -/
theorem g4_mkUnion_shape (y : Bytes) : mkUnion [pub "1", y] = pub "1" ∨ ∃ zs, mkUnion [pub "1", y] = node "union" zs := by
  unfold mkUnion
  have hlen := List.length_mergeSort (le := fun a b => compare a b != .gt) ([pub "1", y].flatMap unionArgs)
  have hmem : ∀ z, z ∈ ([pub "1", y].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) →
      z ∈ [pub "1", y].flatMap unionArgs := fun z hz => (List.mem_mergeSort).1 hz
  generalize ([pub "1", y].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) = L at hlen hmem
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unionArgs_of_none (g4_view_pub "1"),
    List.singleton_append, List.length_cons] at hlen hmem
  match L, hlen, hmem with
  | [z], hlen, hmem =>
    left
    have hz := hmem z (by simp)
    simp only [List.length_cons, List.length_nil] at hlen
    have hy : unionArgs y = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hy] at hz
    simpa using hz
  | [], hlen, _ => simp at hlen
  | _ :: _ :: _, _, _ => exact .inr ⟨_, rfl⟩

theorem g4_xorArgs_u (y : Bytes) : xorArgs (mkUnion [pub "1", y]) = [mkUnion [pub "1", y]] := by
  rcases g4_mkUnion_shape y with h | ⟨zs, h⟩ <;> rw [h]
  · exact xorArgs_of_none (g4_view_pub _)
  · exact xorArgs_node (by decide) (by decide)

/-- **`SQN ⊕ AK` is not a pair**, for `SQN = '1' + y` and `AK = f5(k, R)`. -/
theorem g4_notPair_xor_union {k R y : Bytes} : notPair (mkXor [node "f5" [k, R], mkUnion [pub "1", y]]) := by
  intro p q e
  rw [hpair] at e
  have hU : mkUnion [pub "1", y] ≠ node "pair" [p, q] := by
    rcases g4_mkUnion_shape y with h | ⟨zs, h⟩ <;> rw [h]
    · intro h'; exact pair_ne_pub p q "1" (by rw [hpair]; exact h'.symm)
    · intro h'; exact absurd (node_inj h').1 (by decide)
  unfold mkXor at e
  have hmem : ∀ z, z ∈ xorCancel (([node "f5" [k, R], mkUnion [pub "1", y]].flatMap xorArgs).mergeSort
      (fun a b => compare a b != .gt)) → z = node "f5" [k, R] ∨ z = mkUnion [pub "1", y] := by
    intro z hz
    have := (List.mem_mergeSort).1 (mem_of_mem_xorCancel hz)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, xorArgs_node (f := "f5") (by decide) (by decide),
      g4_xorArgs_u, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at this
    exact this
  generalize xorCancel (([node "f5" [k, R], mkUnion [pub "1", y]].flatMap xorArgs).mergeSort
      (fun a b => compare a b != .gt)) = L at e hmem
  match L, e, hmem with
  | [], e, _ => exact absurd (node_inj e).1 (by decide)
  | [z], e, hmem =>
    rcases hmem z (by simp) with rfl | rfl
    · exact absurd (node_inj e).1 (by decide)
    · exact hU e
  | _ :: _ :: _, e, _ => exact absurd (node_inj e).1 (by decide)

theorem g4_notPair_comm {a b : Bytes} (h : notPair (mkXor [a, b])) : notPair (mkXor [b, a]) := by
  have : mkXor [b, a] = mkXor [a, b] := mkXor_eq_of_parity (fun x => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega)
  rw [this]; exact h

/-- A public key derivation (`f5`, `SHA256`) of values with their invariants is publishable. -/
theorem g4_pubkdf {c : String} (hc : c = "f5" ∨ c = "SHA256") {a b : Bytes} {tr : ProofTrace}
    (ha : a.Invariant tr) (hb : b.Invariant tr) : (node c [a, b]).Publishable tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl <;> decide
  refine g4_pub_of_corrupt (g4_kdf_inv hrole hcr ha hb) rfl ?_
  rw [node_label_kdf hrole hcr]
  change ((kdfLab c _).join _).IsCorrupt _
  rw [kdfLab_pub (by rcases hc with rfl | rfl <;> simp)]
  simp only [Label.isCorrupt_join]
  exact .inl (Label.isCorrupt_pub _)

/-- `runOk` holds for a flat printed tag that is not `<'SEAF','UE','RES_star', _>`. -/
theorem g4_run_flat {a b c : String} {y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : a ≠ "SEAF" ∨ b ≠ "UE" ∨ c ≠ "RES_star") : runOk ⟪pub a, pub b, pub c, y⟫ acts tr :=
  fun _ hr => absurd hr (g4_tag_ne h _ _)

/-- `runOk` for a nested tag. -/
theorem g4_run_nest {a b c : String} {y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : a ≠ "SEAF" ∨ b ≠ "UE" ∨ c ≠ "RES_star") : runOk ⟪pub a, pub b, ⟪pub c, y⟫⟫ acts tr :=
  g4_run_flat (y := y) h

private theorem nest5 (a b c d e : Bytes) :
    (⟪a,b,c,d,e⟫ : Bytes) = ⟪a,b,c,⟪d,e⟫⟫ := rfl

private theorem nest6 (a b c d e f : Bytes) :
    (⟪a,b,c,d,e,f⟫ : Bytes) = ⟪a,b,c,d,⟪e,f⟫⟫ := rfl

theorem hss_receive_air_send_aia_ok : RuleInvF hss_receive_air_send_aia pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have p0 := hprems _ (List.getElem_mem (n := 1) (by simp [hss_receive_air_send_aia]))
  have p2 := hprems _ (List.getElem_mem (n := 2) (by simp [hss_receive_air_send_aia]))
  have p3 := hprems _ (List.getElem_mem (n := 3) (by simp [hss_receive_air_send_aia]))
  simp only [hss_receive_air_send_aia, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact,
    stateInv_user] at p0 p2 p3
  have p0 : chanOk σ.idSN σ.idHN ⟪pub "air", ⟪⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, snid σ.idSN⟫⟫ tr := p0
  have p2 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := p2
  have p3 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := p3
  obtain ⟨hsub, hk, hsupi, hsqn, hhn⟩ := p2
  have hx := p0.2.2.1.2.2 _ rfl
  have hsuci := tuple_args_publishable sig_known rfl hx (by simp) _ (List.mem_cons_self ..)
  have hsnid := tuple_args_publishable sig_known rfl hx (by simp) (snid σ.idSN) (by simp)
  have hsn := tuple_args_publishable sig_known rfl hsnid (by simp) σ.idSN (by simp)
  have h0 := hfr 0 (by decide)
  have hRf := (hpos 0 (by decide)).1
  -- the values the step computes
  have hR : (hss_receive_air_send_aia.RAND fr).Publishable tr := pub_label h0.1 h0.2.1
  have hSqn : (union(pub "1", σ.SqnHSS)).Publishable tr := by
    rw [g4_union2]
    exact mkUnion_publishable (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pub_publishable _ _
      · exact p3.1)
  have hk' := hk.1
  have hRi := hR.1
  have hAK : (f5(σ.k, hss_receive_air_send_aia.RAND fr)).Publishable tr := by
    rw [hf5]; exact g4_pubkdf (.inl rfl) hk' hRi
  have hs : (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))).Publishable tr :=
    g4_xor_pub hSqn hAK
  have hnp : notPair (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))) := by
    rw [xor2, hf5, g4_union2]; exact g4_notPair_comm g4_notPair_xor_union
  have hnp' : notPair (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))) := by
    rw [xor2, hf5, g4_union2]; exact g4_notPair_comm g4_notPair_xor_union
  have hXI : (resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN).Invariant tr := by
    show (KDF(⟪f3(σ.k, hss_receive_air_send_aia.RAND fr), f4(σ.k, hss_receive_air_send_aia.RAND fr)⟫,
      ⟪snid σ.idSN, f2(σ.k, hss_receive_air_send_aia.RAND fr), hss_receive_air_send_aia.RAND fr⟫)).Invariant tr
    rw [hKDF, hf3, hf4, hf2]
    refine g4_kdf_inv role_KDF (by decide) (g4_pair_inv (g4_kdf_inv role_f3 (by decide) hk' hRi)
      (g4_kdf_inv role_f4 (by decide) hk' hRi)) ?_
    refine tuple_Invariant sig_known rfl (by simp) ?_
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsnid.1
    · exact g4_kdf_inv role_f2 (by decide) hk' hRi
    · exact hRi
  have hHX : (SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN,
      hss_receive_air_send_aia.RAND fr)).Publishable tr := by
    rw [hSHA]; exact g4_pubkdf (.inr rfl) hXI hRi
  have hKI := g4_kseaf_inv hk' hRi hsnid.1 hs.1
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [hss_receive_air_send_aia]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [hss_receive_air_send_aia, mask_union, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · trivial
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · rw [nest5]
      exact g4_run_flat (by decide)
    · trivial
    · trivial
    · trivial
  · have hrS : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", ⟪pub "supi", σ.supi⟫⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrK : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)))⟫⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrUE : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)))⟫⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrU : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "supi", σ.supi⟫⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrN : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "snname", σ.idSN⟫⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hA : hssAuth tr'.erase σ.k := by
      obtain ⟨p, e1, e2, -, hsa⟩ := hsub
      exact ⟨tr.length, σ.idHN, σ.supi, p, e1, e2, ⟨p + 3, actionAt_later (erase_later hle) hsa⟩, hrU⟩
    have hSrc : ActionAt tr'.erase tr.length (LAction.user (Action.Src (hss_receive_air_send_aia.RAND fr)
        ⟪xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
          f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, mask_union])
    have hMAC : (f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)).Publishable tr' := by
      rw [hf1]
      refine mac_publishable role_f1 (by decide) (inv_later' hle hk')
        (g4_pair_inv (pub_later hle hSqn).1 (pub_later hle hR).1)
        (.inl ⟨fun s r e => ?_, fun e => absurd e (pair_ne_pub _ _ _)⟩)
      obtain ⟨rfl, rfl⟩ := g4_pair_inj e
      exact ⟨hA, tr.length, hSrc⟩
    have hAU : (⟪xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
        f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫ : Bytes).Publishable tr' := by
      refine tuple_pub (by simp) ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pub_later hle hs
      · exact hMAC
    intro c hc
    simp only [hss_receive_air_send_aia, mask_union, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · show hssOk _ _ _ _ _ _ _ _ _ tr' ∧ _
      exact ⟨⟨ltkOk_later hle ⟨hsub, hk, hsupi, hsqn, hhn⟩, rfl, rfl, pub_later hle hR, hRf, pub_later hle hSqn,
        pub_later hle hsn, hnp', ⟨tr.length, hrS⟩, tr.length, hSrc⟩, pub_later hle hsuci⟩
    · show _ ∧ _
      refine ⟨pub_later hle hSqn, ?_⟩
      rw [g4_union2]
      exact mkUnion_publishable (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact pub_publishable _ _
        · exact pub_later hle p3.2)
    · rw [nest6]
      show chanOk σ.idHN σ.idSN ⟪pub "aia", hss_receive_air_send_aia.RAND fr,
        SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
        kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))),
        ⟪xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
          f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ tr'
      refine ⟨tuple_Invariant sig_known rfl (by simp) ?_, fun tr'' hle' hsc => ?_,
        ⟨fun r s n e => ?_, fun R HX K AU e => ?_, fun x e => ?_⟩,
        .inr ⟨fun R HX K AU e => ?_, fun s e => ?_, fun r s n e => absurd (pub_inj (tuple_head e)) (by decide)⟩⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact (pub_publishable _ _).1
        · exact (pub_later hle hR).1
        · exact (pub_later hle hHX).1
        · exact inv_later' hle hKI
        · exact hAU.1
      · have hK : (kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
            (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)))).Publishable tr'' := by
          refine g4_pub_of_corrupt (inv_later' (Trace.le_trans _ _ _ hle hle') hKI) rfl ?_
          show ((node "KDF" [_, snid σ.idSN]).label tr'').IsCorrupt _
          rw [node_label_kdf role_KDF (by decide)]
          change ((kdfLab "KDF" _).join _).IsCorrupt _
          rw [kdfLab_KDF]
          simp only [Label.isCorrupt_join]
          obtain ⟨p, e1, e2, -, hsa⟩ := hsub
          exact .inl (.inr ⟨_, σ.idSN, rfl, hsc, σ.k, hss_receive_air_send_aia.RAND fr, _, rfl,
            tr.length, σ.idHN, σ.supi, p, e1, e2,
            ⟨p + 3, actionAt_later (erase_later (Trace.le_trans _ _ _ hle hle')) hsa⟩,
            actionAt_later (erase_later hle') hrN, actionAt_later (erase_later hle') hrUE⟩)
        refine tuple_pub (by simp) ?_
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact pub_publishable _ _
        · exact pub_later (Trace.le_trans _ _ _ hle hle') hR
        · exact pub_later (Trace.le_trans _ _ _ hle hle') hHX
        · exact hK
        · exact pub_later hle' hAU
      · exact absurd (pub_inj (tuple_head e)) (by decide)
      · have e' : (⟪pub "aia", hss_receive_air_send_aia.RAND fr,
            SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
            kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
              (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))),
            ⟪xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
              f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ : Bytes) =
            ⟪pub "aia", R, HX, K, AU⟫ := e
        obtain ⟨-, rfl, -, -, rfl⟩ := tuple5_inj e'
        exact ⟨pub_later hle hR, hAU⟩
      · exact absurd (pub_inj (tuple_head (r := []) e)) (by decide)
      · have e' : (⟪pub "aia", hss_receive_air_send_aia.RAND fr,
            SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
            kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
              (xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))),
            ⟪xor(union(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
              f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ : Bytes) =
            ⟪pub "aia", R, HX, K, AU⟫ := e
        obtain ⟨-, rfl, rfl, rfl, -⟩ := tuple5_inj e'
        exact ⟨⟨⟨tr.length, hrK⟩, σ.k, _, _, σ.supi, σ.sqn_root, rfl, subRel_later (erase_later hle) hsub,
          kOk_later hle hk, pub_later hle hsnid, pub_later hle hs, hnp, tr.length, hrN, hrUE⟩,
          σ.k, σ.idSN, union(pub "1", σ.SqnHSS), tr.length, rfl, rfl, hSrc⟩
      · exact absurd (pub_inj (tuple_head e)) (by decide)⟩

/-! # From `AkaExportInv.lean` -/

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

/-! # From `AkaExportOrigin.lean` -/

-- origins of stored facts and their uniqueness
#tamarin_origin_kit

namespace Orig

set_option hygiene false in
/-- The steps behind an action `h ∈ r.actions …` of a step `hstep`: one goal per rule that logs it. -/
macro "act_origin" h:ident : tactic => `(tactic|
  (rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_servNet, init_homeNet, add_subscription, reveal_Ltk_Sym, reveal_Ltk_Sqn, reveal_Ltk_supi, reveal_sk_HN, ue_sqn_increase, ue_send_attachReq, seaf_receive_attachReq_send_air, hss_receive_air_send_aia, seaf_receive_aia_send_authReq, ue_receive_authReq_freshness_success_send_authResp, ue_receive_authReq_fail_freshness_send_sync_failure, seaf_receive_authResp_send_ac, seaf_receive_syncFailure_send_authSync, hss_receive_ac_send_aca, seaf_receive_aca, hss_receive_authSync, ue_key_confirmation, seaf_key_confirmation_check] at $h:ident))

theorem node_eq' {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem tup1 (x : Bytes) : tuple sig [x] = x := rfl

/-- Refute (or decompose) equations between tagged tuples. -/
macro "tag_simp" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons sig_known rfl, tup1, node_eq', List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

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

/-- The secure channel from the HSS step at position `P` to the `RcvS` at `w`: the `send_secure` step that
    consumes the step's `SndS`, and the `receive_secure` step that consumes its `Sec`. -/
def RcvChain (es : List (Entry Fact Action)) (P w : Nat) : Prop :=
  ∃ (p4 : List (Entry Fact Action)) (σ4 : send_secure.Vars) (p3 : List (Entry Fact Action))
    (σ3 : receive_secure.Vars),
    StepAt rules es p4 send_secure σ4 [P + hss_receive_air_send_aia.nFresh + 1 + 2] ∧
    StepAt rules es p3 receive_secure σ3 [p4.length + send_secure.nFresh + 1 + 0] ∧
    w = p3.length + receive_secure.nFresh + 1 + 0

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
  act_origin hact
  obtain ⟨rfl, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es j2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact'
  obtain ⟨e1, rfl⟩ := hact'
  have hp := hss_receive_air_send_aia.unique_RAND hes hl hstep1 hstep e1
  have hi := hstep1.inst_eq hstep hp
  rw [← hi] at hmem'
  simp [Rule.instAt, mkInstance, hss_receive_air_send_aia] at hmem'
  exact hmem'.symm

/-- **The HSS's commits on one `K_seaf` with the UE are one step**: `K_seaf` names the fresh `RAND` of the
    `St_1_HSS` that the step consumes, which one step stored. -/
theorem hss_kseaf_unique {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es i2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact' <;> tag_simp hact'
  have e : kseaf σ.k σ.RAND σ.idSN (xor(σ.Sqn, f5(σ.k, σ.RAND))) =
      kseaf σ'.k σ'.RAND σ'.idSN (xor(σ'.Sqn, f5(σ'.k, σ'.RAND))) := hact'.2.2
  obtain ⟨-, eR, -, -⟩ := kseaf_inj e
  have hln : hs.length = 2 := by have := hstep1.checks.1; simpa [hss_receive_ac_send_aca] using this
  have hln' : hs'.length = 2 := by have := hstep.checks.1; simpa [hss_receive_ac_send_aca] using this
  match hs, hln, hstep1, hs', hln', hstep with
  | [u0, u1], _, h1', [v0, v1], _, h2' =>
    obtain ⟨-, hu⟩ := h1'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    obtain ⟨-, hv⟩ := h2'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    simp only [hss_receive_ac_send_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← eR] at hv
    obtain rfl := same_St_1_HSS_9 hes hl hu hv
    have hp := h1'.same_of_linear hl h2' (k := 0) (u := u0)
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
    omega

/-- **The HSS's commits on one `K_seaf` with the SEAF are one step**: `K_seaf` names the fresh `RAND` of the
    `St_1_HSS` that the step consumes, which one step stored. -/
theorem hss_kseaf_unique_seaf {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es i2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact' <;> tag_simp hact'
  have e : kseaf σ.k σ.RAND σ.idSN (xor(σ.Sqn, f5(σ.k, σ.RAND))) =
      kseaf σ'.k σ'.RAND σ'.idSN (xor(σ'.Sqn, f5(σ'.k, σ'.RAND))) := hact'.2.2
  obtain ⟨-, eR, -, -⟩ := kseaf_inj e
  have hln : hs.length = 2 := by have := hstep1.checks.1; simpa [hss_receive_ac_send_aca] using this
  have hln' : hs'.length = 2 := by have := hstep.checks.1; simpa [hss_receive_ac_send_aca] using this
  match hs, hln, hstep1, hs', hln', hstep with
  | [u0, u1], _, h1', [v0, v1], _, h2' =>
    obtain ⟨-, hu⟩ := h1'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    obtain ⟨-, hv⟩ := h2'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    simp only [hss_receive_ac_send_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← eR] at hv
    obtain rfl := same_St_1_HSS_9 hes hl hu hv
    have hp := h1'.same_of_linear hl h2' (k := 0) (u := u0)
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
    omega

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

/-- A channel from one HSS step ends in one `RcvS`. -/
theorem rcv_down {P w w' : Nat} (h1 : RcvChain es P w) (h2 : RcvChain es P w') : w = w' := by
  obtain ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩ := h1
  obtain ⟨q4, τ4, q3, τ3, t4, t3, rfl⟩ := h2
  have e4 := s4.same_of_linear hl t4 (k := 0) (u := P + hss_receive_air_send_aia.nFresh + 1 + 2)
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
  have e3 := s3.same_of_linear hl t3 (k := 0) (u := p4.length + send_secure.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
    (by rw [e4]; simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
  omega

/-- **The SEAF's commit on `K_seaf` with the HSS**, back to the `aia` it received: the event logs the
    SEAF's `Secret` of the key, and its chain consumed a `RcvS` of an `aia` with that `K_seaf`. -/
theorem aca_up {i : Nat} {a b t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    ∃ w A B R HX AU, AcaChain es i w ∧
      es[w]? = some (.st (.user (Fact.RcvS A B ⟪pub "aia", ⟪R, HX, t, AU⟫⟫))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [seaf_receive_aca] using this
  match hs, hln, hstep with
  | [x0, x1], _, h0 =>
    obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_aca]))
    simp only [seaf_receive_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    obtain ⟨p1, σ1, hs1, s1, rfl, -, -, -, -, -, -, -, eK1⟩ := origin_St_3_SEAF hes hu
    have hln1 : hs1.length = 2 := by have := s1.checks.1; simpa [seaf_receive_authResp_send_ac] using this
    match hs1, hln1, s1 with
    | [y0, y1], _, s1 =>
      obtain ⟨-, hv⟩ := s1.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_authResp_send_ac]))
      simp only [seaf_receive_authResp_send_ac, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hv
      obtain ⟨p2, σ2, hs2, s2, rfl, -, -, -, -, -, -, -, eK2⟩ := origin_St_2_SEAF hes hv
      have hln2 : hs2.length = 2 := by have := s2.checks.1; simpa [seaf_receive_aia_send_authReq] using this
      match hs2, hln2, s2 with
      | [z0, z1], _, s2 =>
        obtain ⟨-, hw⟩ := s2.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aia_send_authReq]))
        simp only [seaf_receive_aia_send_authReq, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hw
        refine ⟨z1, σ2.idHN, σ2.idSN, σ2.RAND, σ2.HXRES_star, σ2.AUTN, ⟨p2, σ2, z0, p1, σ1, y1, pre, σ, x1, s2, s1, h0, rfl⟩, ?_⟩
        rw [hw, ← eK1, ← eK2]
        rfl

omit hd hl in
/-- **Where the `aia` that a SEAF received comes from**: the `SndS` of an HSS step, whose `K_seaf` it carries,
    through the secure channel, or the attacker injected it (logging `Injected`). -/
theorem rcv_origin {w : Nat} {A B R HX t AU : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS A B ⟪pub "aia", ⟪R, HX, t, AU⟫⟫)))) :
    (∃ (p6 : List (Entry Fact Action)) (σ6 : hss_receive_air_send_aia.Vars) (hs6 : List Nat),
      StepAt rules es p6 hss_receive_air_send_aia σ6 hs6 ∧
      t = kseaf σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
            σ6.idSN (xor(f5(σ6.k, hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh)), union(pub "1", σ6.SqnHSS))) ∧
      RcvChain es p6.length w) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫) ∈ ri.actions) := by
  obtain ⟨p3, σ3, hs3, s3, rfl, e0, e1, e2⟩ := origin_RcvS hes hw
  have hln3 : hs3.length = 1 := by have := s3.checks.1; simpa [receive_secure] using this
  match hs3, hln3, s3 with
  | [x0], _, s3 =>
    obtain ⟨-, hx⟩ := s3.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hx
    rw [e0, e1, e2] at hx
    rcases origin_Sec hes hx with ⟨p4, σ4, hs4, s4, rfl, f0, f1, f2⟩ | ⟨p5, σ5, hs5, s5, rfl, f0, f1, f2⟩
    · have hln4 : hs4.length = 1 := by have := s4.checks.1; simpa [send_secure] using this
      match hs4, hln4, s4 with
      | [y0], _, s4 =>
        obtain ⟨-, hy⟩ := s4.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
        simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hy
        rw [f0, f1, f2] at hy
        rcases origin_SndS hes hy with ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ | ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ |
            ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ | ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ | ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩
        all_goals first
          | (exfalso; tag_simp e; done)
          | (left
             refine ⟨p6, σ6, hs6, s6, ?_, ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩⟩
             tag_simp e
             exact e.2.2.1.symm)
    · right
      refine ⟨p5.length + secureChannel_compromised_in.nFresh, _, s5.event, ?_⟩
      rw [← f2]
      simp [Rule.instAt, mkInstance, secureChannel_compromised_in]

/-- **The SEAF's commits on one `K_seaf` with the HSS are one step**, or the attacker injected an `aia` with
    that `K_seaf`: both chains come from HSS steps with the `RAND` of `K_seaf`, which is one step, whose
    `SndS` reaches one `RcvS` and one commit. -/
theorem seaf_kseaf_unique {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 ∨ ∃ (q : Nat) (ri : RuleInstance Action) (R HX AU : Bytes), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫) ∈ ri.actions := by
  obtain ⟨w1, A1, B1, R1, HX1, AU1, c1, hw1⟩ := aca_up hd hes hl h1
  obtain ⟨w2, A2, B2, R2, HX2, AU2, c2, hw2⟩ := aca_up hd hes hl h2
  rcases rcv_origin hes hw1 with ⟨p6, σ6, hs6, s6, et1, r1⟩ | ⟨q, ri, hq, hm⟩
  · rcases rcv_origin hes hw2 with ⟨p7, σ7, hs7, s7, et2, r2⟩ | ⟨q, ri, hq, hm⟩
    · have e : kseaf σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
            σ6.idSN (xor(f5(σ6.k, hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh)), union(pub "1", σ6.SqnHSS))) =
          kseaf σ7.k (hss_receive_air_send_aia.RAND (freshVec p7.length hss_receive_air_send_aia.nFresh))
            σ7.idSN (xor(f5(σ7.k, hss_receive_air_send_aia.RAND (freshVec p7.length hss_receive_air_send_aia.nFresh)), union(pub "1", σ7.SqnHSS))) :=
        et1.symm.trans et2
      obtain ⟨-, eR, -, -⟩ := kseaf_inj e
      have hp := hss_receive_air_send_aia.unique_RAND hes hl s6 s7 eR
      rw [hp] at r1
      exact .inl (aca_down hd hes hl c1 (rcv_down hd hes hl r1 r2 ▸ c2))
    · exact .inr ⟨q, ri, R2, HX2, AU2, hq, hm⟩
  · exact .inr ⟨q, ri, R1, HX1, AU1, hq, hm⟩

/-- The SEAF's commit on `K_seaf` with the HSS logs the SEAF's `Secret` of the key. -/
theorem aca_secret {i : Nat} {a b t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    ActionAt (build es) i (.user (Action.Secret ⟪pub "SEAF", a⟫ (pub "key") t)) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨rfl, -, rfl⟩ := hact
  exact (actionAt_build hd es _ _).2 ⟨_, hri, by simp [Rule.instAt, mkInstance, seaf_receive_aca]⟩

end Uniq

end Orig

/-! # From `AkaExportLabelProofs.lean` -/

/-! ## From the invariant to the lemmas -/

section Final

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
/-- An action logged in a prefix of the trace is logged in the trace. -/
theorem act_full {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : ActionAt trP.erase j a := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).2

/-- Two subscriptions with the same key are one: the same SUPI (positions) and home network (the event
    at `p + 3` logs one `Subscribe`). -/
theorem subRel_unique {s h k q s' h' q' : Bytes} (h1 : subRel s h k q trP.erase) (h2 : subRel s' h' k q' trP.erase) :
    s = s' ∧ h = h' := by
  obtain ⟨p, rfl, ek, -, hs⟩ := h1
  obtain ⟨p', rfl, ek', -, hs'⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (ek.symm.trans ek'); omega
  refine ⟨rfl, ?_⟩
  obtain ⟨ri, hri, -, ⟨-, sqn, hacts⟩⟩ := act_inv hinv hs
  obtain ⟨ri', hri', hm'⟩ := hs'
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

/-- A subscription whose key is revealed: the reveal by its home network is logged. -/
theorem k_revealed {s h k q : Bytes} (hsub : subRel s h k q trP.erase) (hk : revOf trP.erase ⟪pub "k", k⟫) :
    ∃ r, ActionAt trP.erase r (LAction.user (Action.Rev h ⟪pub "k", k⟫)) := by
  obtain ⟨r, X, hr⟩ := hk
  obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hr
  obtain ⟨s2, h2, q2, hsub2, -, hm2⟩ := hrev.1 k rfl
  obtain ⟨-, rfl⟩ := subRel_unique hinv hsub (subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP r)) hsub2)
  exact ⟨r, ri, hri, hm2⟩

/-- A `Running` with a `RES_star` names a UE's `RES_star`. -/
theorem resPub_shape {r : Bytes} (h : resPub trP.erase r) : ∃ k R sn, r = resStar k R sn := by
  obtain ⟨j, a, b, hj⟩ := h
  obtain ⟨ri, hri, -, hrun⟩ := act_inv hinv hj
  obtain ⟨k, R, sn, -, -, -, e, -⟩ := hrun r rfl
  exact ⟨k, R, sn, e⟩

omit hinv in
theorem lift_sub {i : Nat} {s h k q : Bytes} (hsub : subRel s h k q (trP.prefix i).erase) : subRel s h k q trP.erase :=
  subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hsub

/-- `secret_key` for a `K_seaf` whose label is corrupt. -/
theorem secret_key_corrupt {i : Nat} {a t : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "key") t)))
    (hkc : (t.label trP).IsCorrupt trP.erase) :
    (∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨-, hcase⟩ := hs.2.1 rfl
  rcases hcase with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨k, R, sn, s, supi, idHN, sqn, rfl, hsub, hk, hsn, hH, -, -, hnp⟩
  · exact .inl ⟨X, r, act_full hr, ri, hri, hX⟩
  rcases kseaf_corrupt hkc with ⟨⟨r, hr⟩, -⟩ | hp | hp | hkc'
  · exact .inl ⟨sn, r, hr, ri, hri, hsn⟩
  · exfalso
    obtain ⟨k', R', sn', e⟩ := resPub_shape hinv hp
    have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h1 := this.1
    rw [hKDF, hpair] at h1
    exact absurd (node_inj h1).1 (by decide)
  · exfalso
    obtain ⟨k', R', sn', e⟩ := resPub_shape hinv hp
    have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h2 := this.2
    rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h2
    have h3 := (node_inj h2).2
    simp only [List.cons.injEq, and_true] at h3
    exact hnp _ _ (by simpa [tuple] using h3.2)
  · right
    rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1), hk.2.1] at hkc'
    obtain ⟨r, hr⟩ := k_revealed hinv (lift_sub hsub) hkc'
    exact ⟨idHN, k, r, hr, ri, hri, hH⟩

/-- **The SEAF's agreements with the UE** (`commitOk`, third clause), at the commit. -/
theorem commit_seafUe {i : Nat} {a b y : Bytes} {c : Bytes → Bytes → Bytes → Action}
    (hc : c = Action.Commit ∨ c = Action.CommitConf)
    (hi : ActionAt trP.erase i (LAction.user (c a b ⟪pub "SEAF", pub "UE", y⟫))) :
    ((∀ x, y = ⟪pub "supi", x⟫ →
        ∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "UE", y⟫))) ∧
      ∃ t2 j, ActionAt trP.erase j (LAction.user (Action.Running b a t2))) ∨
    (∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
    ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "SEAF", pub "UE", y⟫ ri.actions (trP.prefix i).erase := by
    rcases hc with rfl | rfl
    · exact hinvc
    · exact hinvc.1
  rcases hok.2.2.1 y rfl with ⟨h1, t2, j, hj⟩ | ⟨X, key, r, hr, hX⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · exact .inl ⟨fun x hx => let ⟨j', hj'⟩ := h1 x hx; ⟨j', act_full hj'⟩, t2, j, act_full hj⟩
  · exact .inr (.inl ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)

end Final

/-! # From `AkaExportUe.lean` -/

namespace Orig

theorem len_pos {l : List Bytes} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- The elements of a union of two good values: theirs. -/
theorem unionArgs_mkUnion2 {a b : Bytes} (ha : UGood a) (hb : UGood b) :
    (unionArgs (mkUnion [a, b])).Perm (unionArgs a ++ unionArgs b) := by
  have h1 := len_pos (g2_unionArgs_ne_nil ha)
  have h2 := len_pos (g2_unionArgs_ne_nil hb)
  have hl : 2 ≤ ([a, b].flatMap unionArgs).length := by simp; omega
  have hR : mkUnion [a, b] = node "union" (([a, b].flatMap unionArgs).mergeSort ule) := by
    unfold mkUnion
    split
    · next x hx =>
      have := congrArg List.length hx
      rw [List.length_mergeSort, List.length_singleton] at this
      omega
    · rfl
  rw [hR, unionArgs_union]
  simpa using List.mergeSort_perm _ _

/-- The number of elements of a multiset. -/
def usize (b : Bytes) : Nat := (unionArgs b).length

theorem usize_union {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    usize (union(a, b)) = usize a + usize b := by
  rw [usize, usize, usize, g2_union2, (unionArgs_mkUnion2 (g2_normal_ugood ha) (g2_normal_ugood hb)).length_eq, List.length_append]

theorem usize_pos {a : Bytes} (ha : IsNormal sig a) : 0 < usize a :=
  len_pos (g2_unionArgs_ne_nil (g2_normal_ugood ha))

/-! ## The UE's counter chain -/

/-- The event at `e` consumes the handle `a`. -/
def Consumes (es : List (Entry Fact Action)) (e a : Nat) : Prop :=
  ∃ ri, es[e]? = some (.ev ri) ∧ a ∈ ri.linear

/-- The step whose event is at `e` stores its `Sqn_UE` at `c` (the second conclusion of
    `ue_receive_authReq_freshness_success_send_authResp`, the first of the other rules). -/
def OutUE (es : List (Entry Fact Action)) (e c : Nat) : Prop :=
  ∃ p r σ hs, StepAt rules es p r σ hs ∧ p.length + r.nFresh = e ∧
    c = e + 1 + (if r.name = "ue_receive_authReq_freshness_success_send_authResp" then 1 else 0)

theorem consumes_unique {es : List (Entry Fact Action)} (hl : LinearE es) {e1 e2 a : Nat}
    (h1 : Consumes es e1 a) (h2 : Consumes es e2 a) : e1 = e2 := by
  obtain ⟨r1, he1, hm1⟩ := h1
  obtain ⟨r2, he2, hm2⟩ := h2
  obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 hm1
  obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 hm2
  exact (hl _ _ _ _ _ _ _ he1 he2 hk1 hk2).1

theorem outUE_unique {es : List (Entry Fact Action)} {e c1 c2 : Nat} (h1 : OutUE es e c1) (h2 : OutUE es e c2) :
    c1 = c2 := by
  obtain ⟨p, r, σ, hs, h, he, rfl⟩ := h1
  obtain ⟨p', r', σ', hs', h', he', rfl⟩ := h2
  have ev := h.event
  have ev' := h'.event
  rw [he] at ev
  rw [he', ev] at ev'
  simp only [Option.some.injEq, Entry.ev.injEq] at ev'
  have hname : r.name = r'.name := congrArg RuleInstance.rule ev'
  rw [hname]

section Chain

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- Every `Sqn_UE` of `supi` descends from the `add_subscription` that generated `supi`. -/
theorem ue_root : ∀ u : Nat, ∀ {supi HN S root count : Bytes},
    es[u]? = some (.st (.user (Fact.Sqn_UE supi HN S root count))) →
    ∃ p σ hs, StepAt rules es p add_subscription σ hs ∧ p.length + add_subscription.nFresh + 1 + 1 ≤ u ∧
      supi = add_subscription.supi (freshVec p.length add_subscription.nFresh) := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro supi HN S root count hu
    rcases origin_Sqn_UE hes hu with ⟨p, σ, hs, h, rfl, h0, -⟩ | ⟨p, σ, hs, h, rfl, h0, -⟩ |
        ⟨p, σ, hs, h, rfl, h0, -⟩ | ⟨p, σ, hs, h, rfl, h0, -⟩
    · exact ⟨p, σ, hs, h, Nat.le_refl _, h0.symm⟩
    · obtain ⟨u', hu', hst⟩ := ue_sqn_increase.premAt_0 h
      obtain ⟨p', σ', hs', h', hle, he⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', by omega, h0 ▸ he⟩
    · obtain ⟨u', hu', hst⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_1 h
      obtain ⟨p', σ', hs', h', hle, he⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', by omega, h0 ▸ he⟩
    · obtain ⟨u', hu', hst⟩ := ue_receive_authReq_fail_freshness_send_sync_failure.premAt_1 h
      obtain ⟨p', σ', hs', h', hle, he⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', by omega, h0 ▸ he⟩

/-- Where a `Sqn_UE` comes from: `add_subscription`, or a step that consumed an earlier `Sqn_UE` of
    the same `supi` with a counter that is not larger. -/
theorem ue_prod {b : Nat} {supi HN S root count : Bytes}
    (hb : es[b]? = some (.st (.user (Fact.Sqn_UE supi HN S root count)))) :
    (∃ p σ hs, StepAt rules es p add_subscription σ hs ∧ b = p.length + add_subscription.nFresh + 1 + 1 ∧
      supi = add_subscription.supi (freshVec p.length add_subscription.nFresh)) ∨
    (∃ e b' HN' S' root' count', b' < e ∧ e < b ∧ Consumes es e b' ∧ OutUE es e b ∧
      es[b']? = some (.st (.user (Fact.Sqn_UE supi HN' S' root' count'))) ∧ usize S' ≤ usize S) := by
  rcases origin_Sqn_UE hes hb with ⟨p, σ, hs, h, rfl, h0, -⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ |
      ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩
  · exact .inl ⟨p, σ, hs, h, rfl, h0.symm⟩
  · right
    have hln : hs.length = 2 := by have := h.checks.1; simpa [ue_sqn_increase] using this
    match hs, hln, h with
    | [u0, u1], _, h =>
      obtain ⟨hu0, hst⟩ := h.prem _ (List.getElem_mem (n := 0) (by simp [ue_sqn_increase]))
      simp only [ue_sqn_increase, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu0 hst
      subst h0 h1 h2 h3 h4
      refine ⟨p.length + ue_sqn_increase.nFresh, u0, _, _, _, _, by omega, by omega,
        ⟨_, h.event, by simp [Rule.instAt, mkInstance, ue_sqn_increase, Prem.isLinear]⟩,
        ⟨p, _, σ, _, h, rfl, by simp [ue_sqn_increase]⟩, hst, ?_⟩
      rw [usize_union h.wf.2.2.1 h.wf.2.2.2.2.2]; omega
  · right
    have hln : hs.length = 3 := by
      have := h.checks.1; simpa [ue_receive_authReq_freshness_success_send_authResp] using this
    match hs, hln, h with
    | [u0, u1, u2], _, h =>
      obtain ⟨hu1, hst⟩ := h.prem _ (List.getElem_mem (n := 1)
        (by simp [ue_receive_authReq_freshness_success_send_authResp]))
      simp only [ue_receive_authReq_freshness_success_send_authResp, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact] at hu1 hst
      subst h0 h1 h2 h3 h4
      refine ⟨p.length + ue_receive_authReq_freshness_success_send_authResp.nFresh, u1, _, _, _, _, by omega,
        by omega, ⟨_, h.event, by
          simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp, Prem.isLinear]⟩,
        ⟨p, _, σ, _, h, rfl, by simp [ue_receive_authReq_freshness_success_send_authResp]⟩, hst, ?_⟩
      show usize σ.SqnUE ≤ usize (union(σ.SqnUE, σ.dif))
      rw [usize_union h.wf.2.2.2.2.2.1 h.wf.2.2.2.2.2.2.2.2.1]; omega
  · right
    have hln : hs.length = 4 := by
      have := h.checks.1; simpa [ue_receive_authReq_fail_freshness_send_sync_failure] using this
    match hs, hln, h with
    | [u0, u1, u2, u3], _, h =>
      obtain ⟨hu1, hst⟩ := h.prem _ (List.getElem_mem (n := 1)
        (by simp [ue_receive_authReq_fail_freshness_send_sync_failure]))
      simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact] at hu1 hst
      subst h0 h1 h2 h3 h4
      refine ⟨p.length + ue_receive_authReq_fail_freshness_send_sync_failure.nFresh, u1, _, _, _, _, by omega,
        by omega, ⟨_, h.event, by
          simp [Rule.instAt, mkInstance, ue_receive_authReq_fail_freshness_send_sync_failure, Prem.isLinear]⟩,
        ⟨p, _, σ, _, h, rfl, by simp [ue_receive_authReq_fail_freshness_send_sync_failure]⟩, hst, Nat.le_refl _⟩

/-- **The UE's counter chain is linear and does not decrease**: for `Sqn_UE` entries `a < b` of one
    `supi`, the counter of `a` is not larger, and `a` was consumed by a step whose `Sqn_UE` is not
    after `b`. -/
theorem ue_main (hl : LinearE es) : ∀ b : Nat, ∀ {supi HN S root count : Bytes},
    es[b]? = some (.st (.user (Fact.Sqn_UE supi HN S root count))) →
    ∀ a : Nat, ∀ {HN' S' root' count' : Bytes}, a < b →
    es[a]? = some (.st (.user (Fact.Sqn_UE supi HN' S' root' count'))) →
    usize S' ≤ usize S ∧ ∃ e c, Consumes es e a ∧ OutUE es e c ∧ c ≤ b := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro supi HN S root count hb a HN' S' root' count' hab ha
    rcases ue_prod hes hb with ⟨p, σ, hs, h, rfl, hsupi⟩ |
        ⟨e, b', HN'', S'', root'', count'', hb'e, heb, hcons, hout, hb', hsz⟩
    · exfalso
      obtain ⟨p', σ', hs', h', hle, hsupi'⟩ := ue_root hes a ha
      have e1 := freshVec_get p.length add_subscription.nFresh 0 (by decide)
      have e2 := freshVec_get p'.length add_subscription.nFresh 0 (by decide)
      have hf : freshValue (p.length + 0) 32 = freshValue (p'.length + 0) 32 := by
        rw [← e1, ← e2]; exact hsupi.symm.trans hsupi'
      have := (h.fresh_unique rule_names_nodup h' (by decide) (by decide) hf).1
      omega
    · rcases Nat.lt_trichotomy a b' with hlt | rfl | hgt
      · obtain ⟨hs1, e1, c1, hc1, ho1, hcb⟩ := ih b' (by omega) hb' a hlt ha
        exact ⟨Nat.le_trans hs1 hsz, e1, c1, hc1, ho1, by omega⟩
      · rw [hb'] at ha
        simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Sqn_UE.injEq] at ha
        obtain ⟨-, -, rfl, -, -⟩ := ha
        exact ⟨hsz, e, b, hcons, hout, Nat.le_refl _⟩
      · obtain ⟨-, e1, c1, hc1, ho1, hca⟩ := ih a hab ha b' hgt hb'
        have := consumes_unique hl hc1 hcons
        subst this
        have := outUE_unique ho1 hout
        omega

/-- A `Use(supi, HN, X)` at `j`: its step consumed a `Sqn_UE` of `supi` with a smaller counter, and
    stored `Sqn_UE(supi, HN, X, …)` at `j + 2`; the entries `j + 1` and `j + 2` are not events. -/
theorem ue_use (hd : TraceDisjoint Fact Action) {j : Nat} {supi HN X : Bytes}
    (hj : ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X))) :
    ∃ a HN' S root count, Consumes es j a ∧ OutUE es j (j + 2) ∧
      es[a]? = some (.st (.user (Fact.Sqn_UE supi HN' S root count))) ∧ usize S < usize X ∧
      (∃ root' count', es[j + 2]? = some (.st (.user (Fact.Sqn_UE supi HN X root' count')))) ∧
      (∃ ri, es[j]? = some (.ev ri)) ∧ (∀ k ri, j < k → k ≤ j + 2 → es[k]? ≠ some (.ev ri)) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hln : hs.length = 3 := by
    have := hstep.checks.1; simpa [ue_receive_authReq_freshness_success_send_authResp] using this
  have hc0 := hstep.conc 0 (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have hc1 := hstep.conc 1 (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have hn : ue_receive_authReq_freshness_success_send_authResp.nFresh = 0 := rfl
  match hs, hln, hstep, hri with
  | [u0, u1, u2], _, h, hri =>
    obtain ⟨hu1, hst⟩ := h.prem _ (List.getElem_mem (n := 1)
      (by simp [ue_receive_authReq_freshness_success_send_authResp]))
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.zip_cons_cons, List.zip_nil_right,
      List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact] at hu1 hst
    refine ⟨u1, _, _, _, _, ⟨_, h.event, by
        simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp, Prem.isLinear]⟩,
      ⟨pre, _, σ, _, h, rfl, by simp [ue_receive_authReq_freshness_success_send_authResp]⟩, hst, ?_,
      ⟨_, _, by rw [show pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 2 =
        pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 1 by omega, hc1]; rfl⟩,
      ⟨_, hri⟩, ?_⟩
    · show usize σ.SqnUE < usize (union(σ.SqnUE, σ.dif))
      rw [usize_union h.wf.2.2.2.2.2.1 h.wf.2.2.2.2.2.2.2.2.1]
      have := usize_pos h.wf.2.2.2.2.2.2.2.2.1
      omega
    · intro k ri hk1 hk2 he
      have hk : k = pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∨
          k = pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 1 := by omega
      rcases hk with rfl | rfl
      · rw [hc0] at he; cases he
      · rw [hc1] at he; cases he

end Chain

/-- Two uses of one subscriber counter are the very same event. -/
theorem one_use {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (supi HN X : Bytes) (i j : Nat)
    (both : ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN X)) ∧
            ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X))) : i = j := by
  have hd := trace_disjoint
  obtain ⟨hi, hj⟩ := both
  have key : ∀ i j, i < j → ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN X)) →
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X)) → False := by
    intro i j hij hi hj
    obtain ⟨ai, _, _, _, _, _, hoi, _, _, ⟨ri', ci', hci⟩, _, hnoi⟩ := ue_use hes hd hi
    obtain ⟨aj, HNj, Sj, rootj, countj, hcj, hoj, haj, hszj, _, ⟨rj, hevj⟩, _⟩ := ue_use hes hd hj
    rcases Nat.lt_or_ge aj (i + 2) with hlt | hge
    · obtain ⟨-, e1, c1, hc1, ho1, hc1le⟩ := ue_main hes hl (i + 2) hci aj hlt haj
      have he1 := consumes_unique hl hc1 hcj
      rw [he1] at ho1
      have hc1j := outUE_unique ho1 hoj
      have hj1 : j ≠ i + 1 := fun h => hnoi j rj (by omega) (by omega) hevj
      have hj2 : j ≠ i + 2 := fun h => hnoi j rj (by omega) (by omega) hevj
      omega
    · rcases Nat.lt_or_eq_of_le hge with hlt | heq
      · obtain ⟨hsz, -⟩ := ue_main hes hl aj haj (i + 2) hlt hci
        omega
      · subst heq
        rw [hci] at haj
        simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Sqn_UE.injEq] at haj
        obtain ⟨-, -, rfl, -, -⟩ := haj
        omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

/-- A sum of two distinct values that are their own only elements is a sum node of just these two. -/
theorem mkXor2_perm {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ L.Perm [a, b] := by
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
    exact ⟨[x, y], rfl, hp⟩

/-- `SQN ⊕ AK` determines a counter `SQN` that is a multiset union (`AK` is an `f5`). -/
theorem sqn_xor_cancel {S S' k R : Bytes} {L L' : List Bytes} (hS : S = node "union" L) (hS' : S' = node "union" L')
    (e : xor(S, f5(k, R)) = xor(S', f5(k, R))) : S = S' := by
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have xS : XAtom S := by rw [hS]; exact xorArgs_node (by decide) (by decide)
  have xS' : XAtom S' := by rw [hS']; exact xorArgs_node (by decide) (by decide)
  have hne : S ≠ f5(k, R) := by rw [hf5, hS]; intro h; exact absurd (node_inj h).1 (by decide)
  have hne' : S' ≠ f5(k, R) := by rw [hf5, hS']; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L1, h1, hp1⟩ := mkXor2_perm xS x1 hne
  obtain ⟨L2, h2, hp2⟩ := mkXor2_perm xS' x1 hne'
  rw [xor2, xor2, h1, h2] at e
  have e12 := (node_inj e).2
  subst e12
  have hm : S ∈ [S', f5(k, R)] := (hp1.symm.trans hp2).subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.resolve_right hne

section
variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {es : List (Entry Fact Action)} (hes : trP.erase = build es) {k : Nat} {f : Fact}
    (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

theorem ue_conf_unique (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hl : LinearE es) (hes_eq : trP.erase = build es)
    (huniq : ∀ (supi HN Sqn : Bytes) (i j : Nat), ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN Sqn)) ∧
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN Sqn)) → i = j)
    {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  -- the UE step behind a confirmation: its `St_2_UE`, the step that stored it, and its subscription
  have up : ∀ {i : Nat} {a b : Bytes},
      ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫)) →
      ∃ (pre : List (Entry Fact Action)) (σ : ue_key_confirmation.Vars) (x0 x1 : Nat)
        (pρ : List (Entry Fact Action)) (ρ : ue_receive_authReq_freshness_success_send_authResp.Vars)
        (hsρ : List Nat),
        StepAt rules es pre ue_key_confirmation σ [x0, x1] ∧ i = pre.length + ue_key_confirmation.nFresh ∧
        StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ ∧
        x0 = pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∧
        t = kseaf ρ.k ρ.RAND ρ.idSN (xor(f5(ρ.k, ρ.RAND), union(ρ.SqnUE, ρ.dif))) ∧
        subRel ρ.supi ρ.idHN ρ.k ρ.sqn_root trP.erase := by
    intro i a b h
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    act_origin hact <;> tag_simp hact
    obtain ⟨-, -, rfl⟩ := hact
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [ue_key_confirmation] using this
    match hs, hln, hstep with
    | [x0, x1], _, h0 =>
      obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [ue_key_confirmation]))
      simp only [ue_key_confirmation, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
      obtain ⟨pρ, ρ, hsρ, sρ, rfl, -, -, -, -, -, -, eK⟩ := origin_St_2_UE hes hu
      obtain ⟨u, -, hu1⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_0 sρ
      have hltk : ltkOk ρ.supi ρ.idHN ρ.k ρ.sqn_root trP := stored_es hinv hes_eq hu1
      exact ⟨pre, σ, _, x1, pρ, ρ, hsρ, h0, rfl, sρ, rfl, eK.symm, hltk.1⟩
  obtain ⟨pre, σ, x0, x1, pρ, ρ, hsρ, s0, rfl, sρ, rfl, et, hsub⟩ := up h1
  obtain ⟨pre', σ', x0', x1', pρ', ρ', hsρ', s0', rfl, sρ', rfl, et', hsub'⟩ := up h2
  have hn := sρ.wf
  have hn' := sρ'.wf
  simp only [ue_receive_authReq_freshness_success_send_authResp] at hn hn'
  obtain ⟨-, -, -, -, -, hn1, -, -, hn2, -⟩ := hn
  obtain ⟨-, -, -, -, -, hn1', -, -, hn2', -⟩ := hn'
  obtain ⟨ek, eR, -, masked⟩ := kseaf_inj (et.symm.trans et')
  obtain ⟨_, n⟩ := g2_union_node hn1 hn2
  obtain ⟨_, n'⟩ := g2_union_node hn1' hn2'
  rw [← ek, ← eR, mask_union, mask_union] at masked
  have eS := sqn_xor_cancel n n' masked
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

end

end Orig

end «5G_aka»
