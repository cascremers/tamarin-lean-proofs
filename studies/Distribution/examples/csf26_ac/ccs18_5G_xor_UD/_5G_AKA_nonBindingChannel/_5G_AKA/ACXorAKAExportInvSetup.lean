/- The invariant for the printed non-binding 5G models. Each key carries its serving network and the evidence of the corresponding HSS run.
Adapted from Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKAInvSetup.lean for the printed rules. -/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACXorNormal

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE

-- Use the named trace on the DyLean side of the correspondence.
scoped instance akaExportTrace : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

#tamarin_proof_traces roles [("f1", Tamarin.Role.mac), ("f2", Tamarin.Role.kdf), ("f3", Tamarin.Role.kdf),
  ("f4", Tamarin.Role.kdf), ("f5", Tamarin.Role.kdf), ("f1_star", Tamarin.Role.kdf),
  ("f5_star", Tamarin.Role.kdf), ("KDF", Tamarin.Role.kdf), ("SHA256", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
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
  ∃ j, ActionAt tr j (LAction.user (Action.Src r ⟪xorr(s, f5(k, r)), f1(k, ⟪s, r⟫)⟫))) ∧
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
  ∃ k sn Sqn j, K = kseaf k R sn (xorr(Sqn, f5(k, R))) ∧ HX = SHA256(resStar k R sn, R) ∧
    ActionAt tr j (LAction.user (Action.Src R ⟪xorr(Sqn, f5(k, R)), f1(k, ⟪Sqn, R⟫)⟫))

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
    isFresh RAND = true ∧ Sqn.Publishable tr ∧ idSN.Publishable tr ∧ notPair (xorr(Sqn, f5(k, RAND))) ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Running idHN idSN ⟪pub "SEAF", pub "HSS", ⟪pub "supi", supi⟫⟫))) ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Src RAND ⟪xorr(Sqn, f5(k, RAND)), f1(k, ⟪Sqn, RAND⟫)⟫))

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
        ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", kseaf k R sn (xorr(S, f5(k, R)))⟫⟫) ∈ acts ∧
      ((∃ j, ActionAt tr j (LAction.user (Action.Src R ⟪xorr(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫))) ∨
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
    (∃ k R sn Sqn S j j1 j2, x = kseaf k R sn (xorr(Sqn, f5(k, R))) ∧
      ActionAt tr j (LAction.user (Action.Running b a
        ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", kseaf k R sn (xorr(S, f5(k, R)))⟫⟫)) ∧
      ActionAt tr j1 (LAction.user (Action.Src R ⟪xorr(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫)) ∧
      ActionAt tr j2 (LAction.user (Action.Src R ⟪xorr(Sqn, f5(k, R)), f1(k, ⟪Sqn, R⟫)⟫))) ∨ kRevH acts tr) ∧
  (∀ x, t = ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", x⟫⟫ →
    (∃ k R sn Sqn S j j1 j2, x = kseaf k R sn (xorr(Sqn, f5(k, R))) ∧
      ActionAt tr j (LAction.user (Action.Running b a
        ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", kseaf k R sn (xorr(S, f5(k, R)))⟫⟫)) ∧
      ActionAt tr j1 (LAction.user (Action.Src R ⟪xorr(S, f5(k, R)), f1(k, ⟪S, R⟫)⟫)) ∧
      ActionAt tr j2 (LAction.user (Action.Src R ⟪xorr(Sqn, f5(k, R)), f1(k, ⟪Sqn, R⟫)⟫))) ∨ scRevH acts tr) ∧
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

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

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
      have := tuple_inj_of_free pair_free (by simp) he.2
      simp only [List.cons.injEq, and_true, true_and] at this
      subst this
      have ex := he.1.trans hx
      rw [hKDF, hKDF] at ex
      have e1 := (node_inj ex).2
      simp only [List.cons.injEq, and_true] at e1
      have e2 := tuple_inj_of_free pair_free (xs := [f3(k, R), f4(k, R)]) (ys := [f3(k', R'), f4(k', R')]) (by simp) e1.1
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
  have e1 := tuple_inj_of_free pair_free (xs := [f3(k, R), f4(k, R)]) (ys := [f3(k', R'), f4(k', R')]) (by simp) eb.1
  simp only [List.cons.injEq, and_true] at e1
  rw [hf3, hf3] at e1
  have e3 := (node_inj e1.1).2
  simp only [List.cons.injEq, and_true] at e3
  have e2 := tuple_inj_of_free pair_free (xs := [snid sn, s]) (ys := [snid sn', s']) (by simp) eb.2
  simp only [List.cons.injEq, and_true] at e2
  have e4 := tuple_inj_of_free pair_free (xs := [pub "5G", sn]) (ys := [pub "5G", sn']) (by simp) e2.1
  simp only [List.cons.injEq, and_true, true_and] at e4
  exact ⟨e3.1, e3.2, e4, e2.2⟩

/-- The printed source orders the mask before the sequence number. -/
theorem mask_union (k r a b : Bytes) :
    xorr(f5(k, r), union(a, b)) = xorr(union(a, b), f5(k, r)) := by
  rw [xor2, xor2]
  apply mkXor_eq_of_parityU
  intro x
  simp [List.count_append, Nat.add_comm]

theorem printed_flat (a b c d : Bytes) : (⟪a, b, ⟪c, d⟫⟫ : Bytes) = ⟪a, b, c, d⟫ := rfl

end «5G_aka».AE
