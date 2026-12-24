-- Specialisation of the shared 5G AKA label proof to this printed theory.
/-
  The secrecy and agreement lemmas of
  examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.spthy (the template for the 33 printed copies) (5G AKA, CCS'18), proven with DyLean's methodology, without hypotheses: seven
  secrecy lemmas (the subscriber key `k`, `K_seaf`, the SUPI, at the UE, the SEAF and the HSS) and seven
  agreements (the HSS with the UE on the serving network and the SUPI, the UE with the HSS on the SUPI, the
  SEAF with the HSS on `K_seaf` and the SUPI, also at key confirmation).

  The invariant is `AKAPrintedInvSetup` (labels, predicates, invariants of facts and actions); each rule keeps it
  (`AKAPrintedRulesG1` … `G4`, `rules_ok` in `AKAPrintedInv`). Here: a known secret has a corrupt label, which names
  a reveal or a channel compromise; the subscriptions are unique by key (positions, and the one
  `Subscribe` of the subscription's event), so the reveal is by a party honest at the secret. The
  agreements are the action invariant of the commits (`commitOk`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.NC_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

/-! # From `AKAPrintedInvSetup.lean` -/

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

/-- The protocol's part of the label of `KDF(args)`: corrupt once a UE published it as `RES_star`, or,
    for `KDF(_, <'5G', idSN>)`, once `idSN`'s channels are compromised. -/
def kdfL (args : List Bytes) : Label where
  IsCorrupt tr := resPub tr (node "KDF" args) ∨ ∃ x sn, args = [x, snid sn] ∧ scRev tr sn
  isCorrupt_mono _ _ hle := fun h =>
    h.imp (resPub_later hle) (fun ⟨x, sn, e, h⟩ => ⟨x, sn, e, scRev_later hle h⟩)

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

/-- `f1(k, m)`: for `m = <SQN, RAND>` (`AUTN`), an HSS authenticated with `k`. -/
def macOk (tr : ExecTrace) (k m : Bytes) : Prop := ∀ s r, m = ⟪s, r⟫ → hssAuth tr k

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
    intro _ _ _ k m tr1 tr2 _ _ hle h s r hm
    exact hssAuth_later (Trace.erase.mono tr1 tr2 hle) (h s r hm)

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
    s.Publishable tr ∧ notPair s

/-- A `K_seaf` that the SEAF `sn` received from `hn`: injected, or an honest HSS's. -/
def aiaOk (sn hn K : Bytes) (tr : ProofTrace) : Prop := K.Invariant tr ∧ (scRev tr.erase hn ∨ kseafOk sn hn K tr)

/-- An honest HSS `hn` sent the SUPI `s` to the SEAF `sn`: a subscriber of `hn`, and it logged
    `Running(hn, sn, <'SEAF','HSS',<'supi', s>>)`. -/
def supiAgr (sn hn s : Bytes) (tr : ProofTrace) : Prop :=
  (∃ j, ActionAt tr.erase j (LAction.user (Action.Running hn sn ⟪pub "SEAF", pub "HSS", ⟪pub "supi", s⟫⟫))) ∧
  ∃ k sqn, subRel s hn k sqn tr.erase ∧ supiOk s tr

/-- A SUPI that the SEAF `sn` received from `hn`: injected, or an honest HSS's. -/
def acaOk (sn hn s : Bytes) (tr : ProofTrace) : Prop := s.Invariant tr ∧ (scRev tr.erase hn ∨ supiAgr sn hn s tr)

/-- What an honest sender `A` sends to `B` in a secure channel, as the receivers need it. -/
def chanHonest (A B m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ → kseafOk B A K tr) ∧
  (∀ s, m = ⟪pub "aca", ⟪pub "confirm", s⟫⟫ → supiAgr B A s tr)

/-- The parts of channel messages that their receivers publish or store as public: the `RES_star` of `ac`,
    the `RAND` and `AUTN` of `aia`, the contents of `air` (the SUCI and `SNID`). -/
def pubParts (m : Bytes) (tr : ProofTrace) : Prop :=
  (∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → r.Publishable tr) ∧
  (∀ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ → R.Publishable tr ∧ AU.Publishable tr) ∧
  (∀ x, m = ⟪pub "air", x⟫ → x.Publishable tr)

/-- A message in a secure channel from `A` to `B`. -/
def chanOk (A B m : Bytes) (tr : ProofTrace) : Prop :=
  m.Invariant tr ∧ (∀ tr', tr ≤ tr' → scRev tr'.erase B → m.Publishable tr') ∧ pubParts m tr ∧
    (scRev tr.erase A ∨ chanHonest A B m tr)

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
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Running idHN idSN ⟪pub "SEAF", pub "HSS", ⟪pub "supi", supi⟫⟫))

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
  obtain ⟨⟨j, hj⟩, k, R, s, supi, sqn, e, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨j, actionAt_later (erase_later hle) hj⟩, k, R, s, supi, sqn, e, subRel_later (erase_later hle) h1,
    kOk_later hle h2, pub_later hle h3, pub_later hle h4, h5⟩

theorem aiaOk_later {sn hn K : Bytes} (h : aiaOk sn hn K tr1) : aiaOk sn hn K tr2 :=
  ⟨inv_later' hle h.1, h.2.imp (scRev_later (erase_later hle)) (kseafOk_later hle)⟩

theorem supiAgr_later {sn hn s : Bytes} (h : supiAgr sn hn s tr1) : supiAgr sn hn s tr2 := by
  obtain ⟨⟨j, hj⟩, k, sqn, h1, h2⟩ := h
  exact ⟨⟨j, actionAt_later (erase_later hle) hj⟩, k, sqn, subRel_later (erase_later hle) h1, supiOk_later hle h2⟩

theorem acaOk_later {sn hn s : Bytes} (h : acaOk sn hn s tr1) : acaOk sn hn s tr2 :=
  ⟨inv_later' hle h.1, h.2.imp (scRev_later (erase_later hle)) (supiAgr_later hle)⟩

theorem chanOk_later {A B m : Bytes} (h : chanOk A B m tr1) : chanOk A B m tr2 :=
  ⟨inv_later' hle h.1, fun tr' h2 hs => h.2.1 tr' (Trace.le_trans _ _ _ hle h2) hs,
    ⟨fun r s n e => pub_later hle (h.2.2.1.1 r s n e),
      fun R HX K AU e => ⟨pub_later hle (h.2.2.1.2.1 R HX K AU e).1, pub_later hle (h.2.2.1.2.1 R HX K AU e).2⟩,
      fun x e => pub_later hle (h.2.2.1.2.2 x e)⟩,
    h.2.2.2.imp (scRev_later (erase_later hle))
      (fun hh => ⟨fun R HX K AU e => kseafOk_later hle (hh.1 R HX K AU e), fun s e => supiAgr_later hle (hh.2 s e)⟩)⟩

theorem hssOk_later {idHN supi idSN SNID k Sqn XRES RAND sqn : Bytes}
    (h : hssOk idHN supi idSN SNID k Sqn XRES RAND sqn tr1) : hssOk idHN supi idSN SNID k Sqn XRES RAND sqn tr2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, j, hj⟩ := h
  exact ⟨ltkOk_later hle h1, h2, h3, pub_later hle h4, h5, pub_later hle h6, pub_later hle h7, h8, j,
    actionAt_later (erase_later hle) hj⟩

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
          RAND.Publishable tr ∧ HX.Invariant tr ∧ aiaOk idSN idHN K tr
    | .St_2_UE _ supi idHN k sqn _ K => ltkOk supi idHN k sqn tr ∧ K.Invariant tr ∧ ueAuth supi idHN k tr.erase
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
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨h1, pub_later hle h2, pub_later hle h3, pub_later hle h4, pub_later hle h5, inv_later' hle h6,
        aiaOk_later hle h7⟩
    | St_2_UE _ supi idHN k sqn _ K =>
      exact ⟨ltkOk_later hle h.1, inv_later' hle h.2.1, ueAuth_later (erase_later hle) h.2.2⟩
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
    LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "supi", supi⟫⟫) ∈ acts

/-- A reveal of some subscriber key by an honest party of the event. -/
def kRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  ∃ X key j, ActionAt tr j (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧ honestIn X acts

/-- A compromise of the channels of an honest party of the event. -/
def scRevH (acts : List (LAction Action)) (tr : ExecTrace) : Prop := ∃ X, scRev tr X ∧ honestIn X acts

/-- The agreements that the lemmas ask of a commit `Commit(a, b, t)` (or `CommitConf`). -/
def commitOk (a b t : Bytes) (acts : List (LAction Action)) (tr : ExecTrace) : Prop :=
  (∀ x, t = ⟪pub "HSS", pub "UE", ⟪pub "snname", x⟫⟫ ∨ t = ⟪pub "HSS", pub "UE", ⟪pub "supi", x⟫⟫ ∨
      t = ⟪pub "UE", pub "HSS", ⟪pub "supi", x⟫⟫ →
    (∃ j, ActionAt tr j (LAction.user (Action.Running b a t))) ∨ kRevH acts tr) ∧
  (∀ x, t = ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", x⟫⟫ ∨ t = ⟪pub "SEAF", pub "HSS", ⟪pub "supi", x⟫⟫ →
    (∃ j, ActionAt tr j (LAction.user (Action.Running b a t))) ∨ scRevH acts tr)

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
    | .CommitConf a b t => commitOk a b t acts tr.erase
    | .Secret _ l t => secretOk l t acts tr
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

/-- **`K_seaf` is corrupt only if its serving network's channels are compromised, a UE published it or
    its inner derivation as `RES_star`, or its key is corrupt.** -/
theorem kseaf_corrupt {k R sn s : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((kseaf k R sn s).label tr).IsCorrupt trL) :
    scRev trL sn ∨ resPub trL (kseaf k R sn s) ∨ resPub trL (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫)) ∨
      (k.label tr).IsCorrupt trL := by
  have e : kseaf k R sn s = node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] := hKDF _ _
  rw [e] at h
  rcases kdf_corrupt role_KDF (by decide) h with h1 | h1
  · change (kdfLab "KDF" _).IsCorrupt trL at h1
    rw [kdfLab_KDF] at h1
    rcases h1 with h1 | ⟨x, s', he, hs⟩
    · exact .inr (.inl (e ▸ h1))
    · simp only [List.cons.injEq, and_true] at he
      have := tuple_inj sig_known rfl (by simp) he.2
      simp only [List.cons.injEq, and_true, true_and] at this
      exact .inl (this ▸ hs)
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

/-! # From `AKAPrintedRulesG1.lean` -/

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
    (haia : ∀ R HX K AU, m ≠ ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) (haca : ∀ s, m ≠ ⟪pub "aca", ⟪pub "confirm", s⟫⟫) :
    chanOk A B m tr :=
  ⟨hm.1, fun _ hle _ => Bytes.Publishable.mono_fast _ _ _ hle hm, g1_pubParts_of_pub hm,
    .inr ⟨fun R HX K AU e => absurd e (haia R HX K AU), fun s e => absurd e (haca s)⟩⟩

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
    · trivial
  · intro c hc
    simp only [secureChannel_compromised_in, List.mem_singleton] at hc
    subst hc
    have hx' := pub_later hle hx
    exact ⟨hx'.1, fun tr'' hle' _ => pub_later hle' hx', g1_pubParts_of_pub hx',
      .inl ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_in])⟩⟩⟩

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
      (fun s e => g1_tag_ne (by decide) e)⟩

/-! # From `AKAPrintedRulesG2.lean` -/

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
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(σ.SqnHSS, f5(σ.k, σ.RAND)), f1(σ.k, ⟪σ.SqnHSS, σ.RAND⟫)⟫,
    pub "5G", σ.idSN⟫)) (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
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
  simp only [Prem.fact, stateInv_In] at h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  obtain ⟨-, -, -, -, -, hnSqn, -, -, hndif, -⟩ := hwf
  have hRAND := tuple_args_publishable sig_known rfl h3 (by simp) σ.RAND (by simp)
  have hidSN := tuple_args_publishable sig_known rfl h3 (by simp) σ.idSN (by simp)
  have hAM := tuple_args_publishable sig_known rfl h3 (by simp)
    ⟪xor(f5(σ.k, σ.RAND), union(σ.SqnUE, σ.dif)), f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫ (by simp)
  have hX := tuple_args_publishable sig_known rfl hAM (by simp) (xor(f5(σ.k, σ.RAND), union(σ.SqnUE, σ.dif)))
    (by simp)
  have hM := tuple_args_publishable sig_known rfl hAM (by simp) (f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫))
    (by simp)
  obtain ⟨hnp, hU⟩ := g2_xor_union (k := σ.k) (R := σ.RAND) hnSqn hndif
  have hUp := xorArgs_publishable hX _ hU
  have hdif : σ.dif.Publishable tr := by
    rw [g2_union2] at hUp; exact mkUnion_args_publishable hUp _ (by simp)
  -- the MAC in `AUTN`: an HSS of the subscriber authenticated `k`, or `k` was revealed
  have hagr : (∃ j, ActionAt tr.erase j
        (LAction.user (Action.Running σ.idHN σ.supi ⟪pub "UE", pub "HSS", ⟪pub "supi", σ.supi⟫⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rw [hf1] at hM
    rcases mac_inv role_f1 (by decide) hM with h | h
    · exact .inl (g2_hss htr h1.1 (h _ _ rfl))
    · exact .inr (g2_krev htr h1.1 h1.2.1 h)
  have hsnid : (snid σ.idSN).Publishable tr :=
    tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact pub_publishable "5G" tr
      · exact hidSN)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_cons, List.not_mem_nil,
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
      refine ⟨σ.k, σ.RAND, σ.idSN, σ.supi, σ.idHN, σ.sqn_root, hr', h1.1, ?_, ?_⟩
      · simp only [g2_flat4]; simp [ue_receive_authReq_freshness_success_send_authResp]
      · simp only [g2_flat4]; simp [ue_receive_authReq_freshness_success_send_authResp]
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · -- `Secret(<'UE', supi>, 'key', K_seaf)`
      refine ⟨fun h => absurd h (pub_ne (by decide)), fun _ => ⟨?_, .inr ⟨σ.k, σ.RAND, σ.idSN,
        xor(f5(σ.k, σ.RAND), union(σ.SqnUE, σ.dif)), σ.supi, σ.idHN, σ.sqn_root, rfl, h1.1, h1.2.1,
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
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · -- `Commit(supi, idHN, <'UE','HSS','supi', supi>)`: the MAC
      refine ⟨fun x _ => ?_, fun x hx => ?_⟩
      · rcases hagr with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩
      · exfalso; rcases hx with h | h <;> g2_refute h
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · trivial
    · trivial
    · trivial
  · intro c hc
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ltkOk_later hle h1, g2_kseaf_inv (inv_later' hle h1.2.1.1) (pub_later hle hRAND).1
        (pub_later hle hidSN).1 (pub_later hle hX).1, ueAuth_later (erase_later hle) hagr⟩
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
    exact hj (Action.Running σ.supi σ.idSN ⟪pub "SEAF", pub "UE", pub "RES_star",
      KDF(⟪f3(σ.k, σ.RAND), f4(σ.k, σ.RAND)⟫, ⟪⟪pub "5G", σ.idSN⟫, f2(σ.k, σ.RAND), σ.RAND⟫)⟫)
      (by simp [ue_receive_authReq_freshness_success_send_authResp])⟩

theorem ue_key_confirmation_ok : RuleInvF ue_key_confirmation pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root σ.idSN σ.K_seaf)))
    (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr ∧ σ.K_seaf.Invariant tr ∧ ueAuth σ.supi σ.idHN σ.k tr.erase := h1
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [ue_key_confirmation], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_key_confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · -- `CommitConf(supi, idHN, <'UE','HSS','supi', supi>)`: the authentication of the earlier step
      refine ⟨fun x _ => ?_, fun x hx => ?_⟩
      · rcases h1.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
      · exfalso; rcases hx with h | h <;> g2_refute h
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
    · trivial
    · trivial
    · trivial
    · trivial
  · intro o ho
    simp only [ue_key_confirmation, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    exact mac_publishable role_f1 (by decide) (inv_later' hle h1.2.1) (pub_publishable "UE" tr').1
      (.inl (fun s r h => absurd h.symm (pair_ne_pub _ _ _)))⟩

/-! # From `AKAPrintedRulesG3.lean` -/

/-! ## Helpers -/

/-- A publishable message whose tag is neither `aia` nor `aca` is a fine channel message (its parts are
    publishable). -/
theorem g3_chanOk_pub {A B m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr)
    (haia : ∀ R HX K AU, m ≠ ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) (haca : ∀ s, m ≠ ⟪pub "aca", ⟪pub "confirm", s⟫⟫) :
    chanOk A B m tr := by
  refine ⟨hm.1, fun tr' hle _ => pub_later hle hm,
    ⟨fun r s n e => ?_, fun R HX K AU e => absurd e (haia R HX K AU), fun x e => ?_⟩,
    .inr ⟨fun R HX K AU e => absurd e (haia R HX K AU), fun s e => absurd e (haca s)⟩⟩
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

/-- `commitOk` of a `<'SEAF','UE', …>` commit. -/
theorem g3_commitOk_seafUe {a b x y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace} :
    commitOk a b ⟪pub "SEAF", pub "UE", x, y⟫ acts tr :=
  ⟨fun _ h => absurd h g3_commit_ueHss, fun _ h => absurd h g3_commit_seafUe⟩

/-- `commitOk` of a `<'SEAF','HSS', l, v>` commit, from `Running(b, a, t)` or a compromise of an honest
    party's channels. -/
theorem g3_commitOk_seafHss {a b l v : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "HSS", l, v⟫))) ∨ scRevH acts tr) :
    commitOk a b ⟪pub "SEAF", pub "HSS", l, v⟫ acts tr :=
  ⟨fun _ h' => absurd h' g3_commit_ueHss, fun _ _ => h⟩

/-- `f1(K, 'SEAF')` and `f1(K, 'UE')` are publishable: the MAC predicate holds of messages that are no pairs. -/
theorem g3_f1_pub {K : Bytes} {s : String} {tr : ProofTrace} (hK : K.Invariant tr) :
    (f1(K, pub s)).Publishable tr := by
  rw [hf1]
  exact mac_publishable role_f1 (by decide) hK (pub_publishable s tr).1
    (.inl fun a b e => absurd e.symm (pair_ne_pub a b s))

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
      exact g3_chanOk_pub hm (fun _ _ _ _ => g3_head_ne (by decide)) (fun _ => g3_head_ne (by decide))⟩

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
    have haia : aiaOk σ.idSN σ.idHN σ.K_seaf tr := ⟨hK, h2.2.2.2.imp id (fun hh => hh.1 _ _ _ _ rfl)⟩
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aia_send_authReq, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact g3_runOk_head (by decide)
    · intro c hc
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at hc
      subst hc
      exact ⟨e1, pub_later hle h11, pub_later hle h12, pub_later hle h13, pub_later hle hR, inv_later' hle hHX,
        aiaOk_later hle haia⟩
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
    obtain ⟨e1, h11, h12, h13, h14, -, h16⟩ := h1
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
        exact g3_chanOk_pub hm (fun _ _ _ _ => g3_head_ne (by decide)) (fun _ => g3_head_ne (by decide))⟩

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
      refine ⟨?_, h2.2.2.2.imp id (fun hh => hh.2 σ.supi rfl)⟩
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
      rcases haia.2 with hr | hk
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl hk.1
    have hU : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "supi", σ.supi⟫))) ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ha
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl ha.1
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
        rcases haia.2 with hr | ⟨-, k, R, s, supi, sqn, e, hsub, hk, hsnid, hs, hnp⟩
        · exact .inl ⟨σ.idHN, hr, hH⟩
        · exact .inr ⟨k, R, σ.idSN, s, supi, σ.idHN, sqn, e, hsub, hk, hN, hH, hsnid, hs, hnp⟩
      · -- `Secret(<'SEAF', idSN>, 'supi', supi)`
        refine ⟨fun e => absurd e (pub_ne (by decide)), fun e => absurd e (pub_ne (by decide)), fun _ => ⟨haca.1, ?_⟩⟩
        rcases haca.2 with hr | ⟨-, k, sqn, hsub, hsupi⟩
        · exact .inl ⟨σ.idHN, hr⟩
        · exact .inr ⟨σ.idHN, k, sqn, hsub, hsupi, hS, hH⟩
      · exact g3_commitOk_seafHss hK
      · exact g3_commitOk_seafHss hU
      · refine ⟨fun _ h' => absurd h' g3_commit_ueHss, fun x h' => ?_⟩
        rcases h' with e | e <;> exact absurd e (g3_third_ne (by decide))
      · exact g3_commitOk_seafUe
      · exact g3_commitOk_seafUe
      · exact g3_commitOk_seafUe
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
      exact g3_f1_pub (inv_later' hle haia.1)⟩

theorem seaf_key_confirmation_check_ok : RuleInvF seaf_key_confirmation_check pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.RES_star σ.K_seaf σ.supi))) (by simp [seaf_key_confirmation_check])
    simp only [Prem.fact, stateInv_user] at h1
    obtain ⟨haia, haca⟩ := h1
    have hH : honestIn σ.idHN ((seaf_key_confirmation_check.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_key_confirmation_check]
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [seaf_key_confirmation_check], by simp [seaf_key_confirmation_check]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [seaf_key_confirmation_check, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine g3_commitOk_seafHss ?_
      rcases haia.2 with hr | hk
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl hk.1
    · refine g3_commitOk_seafHss ?_
      rcases haca.2 with hr | ha
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl ha.1
    · exact g3_commitOk_seafUe
    · exact g3_commitOk_seafUe
    · trivial
    · trivial
    · trivial
    · trivial⟩

/-! # From `AKAPrintedRulesG4.lean` -/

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
      ActionAt tr.erase j (LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "supi", supi⟫⟫))) ∨
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  have hc := corrupt_of_canFlow hp.2
  rcases resStar_corrupt hc with ⟨j, a, b, hj⟩ | hkc
  · obtain ⟨ri, hri, -, hinv⟩ := act_inv htr hj
    have hinv : runOk _ ri.actions (tr.prefix j).erase := hinv
    obtain ⟨k', R', sn', supi', idHN', sqn', e, hsub', m1, m2⟩ := hinv _ rfl
    obtain ⟨rfl, rfl, rfl⟩ := g4_resStar_inj e
    obtain ⟨rfl, rfl⟩ := g4_subRel_same htr hsub (g4_subRel_up hsub')
    exact .inl ⟨j, ⟨ri, hri, m1⟩, ⟨ri, hri, m2⟩⟩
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
    (h2 : (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "K_seaf") ∧ (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "supi")) :
    commitOk A B ⟪pub a, pub b, pub c, y⟫ acts tr := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso
  · rcases hx with hx | hx | hx
    · exact g4_tag_ne h1.1 _ _ hx
    · exact g4_tag_ne h1.2.1 _ _ hx
    · exact g4_tag_ne h1.2.2 _ _ hx
  · rcases hx with hx | hx
    · exact g4_tag_ne h2.1 _ _ hx
    · exact g4_tag_ne h2.2 _ _ hx

/-- `commitOk` for a flat `<'HSS','UE', c, y>` tag whose agreement holds or whose key was revealed. -/
theorem g4_commit_hss_ue {A B y : Bytes} {c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running B A ⟪pub "HSS", pub "UE", pub c, y⟫))) ∨ kRevH acts tr) :
    commitOk A B ⟪pub "HSS", pub "UE", pub c, y⟫ acts tr := by
  refine ⟨fun x _ => h, fun x hx => ?_⟩
  exfalso
  rcases hx with hx | hx
  · exact g4_tag_ne (.inl (by decide)) _ _ hx
  · exact g4_tag_ne (.inl (by decide)) _ _ hx

theorem hss_receive_ac_send_aca_ok : RuleInvF hss_receive_ac_send_aca pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
  have h2 := hprems _ (List.getElem_mem (n := 1) (by simp [hss_receive_ac_send_aca]))
  simp only [hss_receive_ac_send_aca, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact, stateInv_user] at h1 h2
  have h1 : hssOk σ.idHN σ.supi σ.idSN (snid σ.idSN) σ.k σ.Sqn σ.XRES_star σ.RAND σ.sqn_root tr ∧
      σ.suci.Publishable tr := h1
  have h2 : chanOk σ.idSN σ.idHN ⟪pub "ac", ⟪σ.XRES_star, σ.suci, snid σ.idSN⟫⟫ tr := h2
  obtain ⟨⟨⟨hsub, hk, hsupi, hsqn, hhn⟩, -, hx, hR, hRf, hSqn, hsn, hnp, hrun⟩, hsuci⟩ := h1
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
    -- Commit(idHN, idSN, <'HSS','SEAF', …>), three times
    · exact g4_commit_flat (by decide) (by decide)
    · exact g4_commit_flat (by decide) (by decide)
    · exact g4_commit_flat (by decide) (by decide)
    -- Commit(idHN, supi, <'HSS','UE','K_seaf', …>)
    · exact g4_commit_flat (by decide) (by decide)
    -- Commit(idHN, supi, <'HSS','UE','snname', idSN>)
    · refine g4_commit_hss_ue ?_
      rcases agree with ⟨j, hj1, -⟩ | ⟨j, hj⟩
      · exact .inl ⟨j, hj1⟩
      · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','supi', supi>)
    · refine g4_commit_hss_ue ?_
      rcases agree with ⟨j, -, hj2⟩ | ⟨j, hj⟩
      · exact .inl ⟨j, hj2⟩
      · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','RAND', RAND>)
    · exact g4_commit_flat (by decide) (by decide)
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
      ⟨fun r s n e => ?_, fun R HX K AU e => ?_, fun x e => ?_⟩, .inr ⟨fun R HX K AU e => ?_, fun s e => ?_⟩⟩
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
      exact ⟨⟨j, actionAt_later (erase_later hle) hj⟩, σ.k, σ.sqn_root, subRel_later (erase_later hle) hsub, hsupi'⟩⟩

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
  have hs : (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS))).Publishable tr :=
    g4_xor_pub hAK hSqn
  have hnp : notPair (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS))) := by
    rw [xor2, hf5, g4_union2]; exact g4_notPair_xor_union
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
    simp only [hss_receive_air_send_aia, List.mem_cons, List.not_mem_nil, or_false] at ha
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
    · exact g4_run_flat (y := ⟪_, _⟫) (by decide)
    · trivial
    · trivial
    · trivial
  · have hrS : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "supi", σ.supi⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia])
    have hrK : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "K_seaf",
          kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
            (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS)))⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia])
    have hrU : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", pub "supi", σ.supi⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia])
    have hA : hssAuth tr'.erase σ.k := by
      obtain ⟨p, e1, e2, -, hsa⟩ := hsub
      exact ⟨tr.length, σ.idHN, σ.supi, p, e1, e2, ⟨p + 3, actionAt_later (erase_later hle) hsa⟩, hrU⟩
    have hMAC : (f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)).Publishable tr' := by
      rw [hf1]
      exact mac_publishable role_f1 (by decide) (inv_later' hle hk')
        (g4_pair_inv (pub_later hle hSqn).1 (pub_later hle hR).1) (.inl (fun _ _ _ => hA))
    have hAU : (⟪xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS)),
        f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫ : Bytes).Publishable tr' := by
      refine tuple_pub (by simp) ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pub_later hle hs
      · exact hMAC
    intro c hc
    simp only [hss_receive_air_send_aia, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · show hssOk _ _ _ _ _ _ _ _ _ tr' ∧ _
      exact ⟨⟨ltkOk_later hle ⟨hsub, hk, hsupi, hsqn, hhn⟩, rfl, rfl, pub_later hle hR, hRf, pub_later hle hSqn,
        pub_later hle hsn, hnp', tr.length, hrS⟩, pub_later hle hsuci⟩
    · show _ ∧ _
      refine ⟨pub_later hle hSqn, ?_⟩
      rw [g4_union2]
      exact mkUnion_publishable (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact pub_publishable _ _
        · exact pub_later hle p3.2)
    · show chanOk σ.idHN σ.idSN ⟪pub "aia", hss_receive_air_send_aia.RAND fr,
        SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
        kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS))),
        ⟪xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS)),
          f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ tr'
      refine ⟨tuple_Invariant sig_known rfl (by simp) ?_, fun tr'' hle' hsc => ?_,
        ⟨fun r s n e => ?_, fun R HX K AU e => ?_, fun x e => ?_⟩, .inr ⟨fun R HX K AU e => ?_, fun s e => ?_⟩⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact (pub_publishable _ _).1
        · exact (pub_later hle hR).1
        · exact (pub_later hle hHX).1
        · exact inv_later' hle hKI
        · exact hAU.1
      · have hK : (kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
            (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS)))).Publishable tr'' := by
          refine g4_pub_of_corrupt (inv_later' (Trace.le_trans _ _ _ hle hle') hKI) rfl ?_
          show ((node "KDF" [_, snid σ.idSN]).label tr'').IsCorrupt _
          rw [node_label_kdf role_KDF (by decide)]
          change ((kdfLab "KDF" _).join _).IsCorrupt _
          rw [kdfLab_KDF]
          simp only [Label.isCorrupt_join]
          exact .inl (.inr ⟨_, σ.idSN, rfl, hsc⟩)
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
              (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS))),
            ⟪xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS)),
              f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ : Bytes) =
            ⟪pub "aia", R, HX, K, AU⟫ := e
        obtain ⟨-, rfl, -, -, rfl⟩ := tuple5_inj e'
        exact ⟨pub_later hle hR, hAU⟩
      · exact absurd (pub_inj (tuple_head (r := []) e)) (by decide)
      · have e' : (⟪pub "aia", hss_receive_air_send_aia.RAND fr,
            SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
            kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
              (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS))),
            ⟪xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), union(pub "1", σ.SqnHSS)),
              f1(σ.k, ⟪union(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ : Bytes) =
            ⟪pub "aia", R, HX, K, AU⟫ := e
        obtain ⟨-, -, -, rfl, -⟩ := tuple5_inj e'
        exact ⟨⟨tr.length, hrK⟩, σ.k, _, _, σ.supi, σ.sqn_root, rfl, subRel_later (erase_later hle) hsub,
          kOk_later hle hk, pub_later hle hsnid, pub_later hle hs, hnp⟩
      · exact absurd (pub_inj (tuple_head e)) (by decide)⟩

/-! # From `AKAPrintedInv.lean` -/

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

/-! # From `AKAPrintedLabelProofs.lean` -/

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

/-- A `Subscribe` of a subscriber's SUPI names its home network. -/
theorem subAt_hn {s h k q h' : Bytes} (hsub : subRel s h k q trP.erase) (ha : subAt trP.erase s h') : h' = h := by
  obtain ⟨p, rfl, -, -, hs⟩ := hsub
  obtain ⟨j, hj⟩ := ha
  obtain ⟨ri, hri, -, ⟨⟨p', e, hl⟩, -⟩⟩ := act_inv hinv hj
  obtain rfl : p' = p := freshAt_inj e.symm
  have hjl : j < trP.length := by
    obtain ⟨ri', hri', -⟩ := hj
    have := Trace.lt_length_of_eventLoggedAt _ _ _ hri'
    rw [Trace.length_erase] at this; omega
  rw [Trace.length_prefix] at hl
  obtain rfl : j = p' + 3 := by omega
  obtain ⟨ri2, hri2, -, ⟨-, sqn, hacts⟩⟩ := act_inv hinv hs
  obtain ⟨ri', hri', hm'⟩ := hj
  obtain rfl := eventLoggedAt_unique hri2 hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

omit hinv in
theorem hnKey_unique {X Y sk : Bytes} (h1 : hnKey X sk) (h2 : hnKey Y sk) : X = Y := by
  obtain ⟨q, rfl, rfl⟩ := h1
  obtain ⟨q', e, rfl⟩ := h2
  rw [freshAt_inj e]

omit hinv in
theorem lift_sub {i : Nat} {s h k q : Bytes} (hsub : subRel s h k q (trP.prefix i).erase) : subRel s h k q trP.erase :=
  subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hsub

/-- **Secrecy of a subscriber key**: a known key `k` of a `Secret(_, 'k', k)` was revealed, and the
    reveal by its home network, honest at the secret, is logged. -/
theorem secret_k {i : Nat} {a t : Bytes} (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "k") t))) :
    (¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨supi, idHN, sqn, hsub, hH, hk⟩ := hs.1 rfl
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1), hk.2.1] at hkc
    obtain ⟨r, hr⟩ := k_revealed hinv (lift_sub hsub) hkc
    exact ⟨idHN, t, r, hr, ri, hri, hH⟩
  · exact .inl hK

/-- **Secrecy of `K_seaf`**: a known `K_seaf = KDF(KDF(<CK, IK>, <SNID, s>), SNID)` of a `Secret(_, 'key', _)`:
    the serving network's channels were compromised, or its key was revealed (a UE's `RES_star` is not
    a `K_seaf`, nor its inner derivation, since `s` is not a pair). -/
theorem secret_key {i : Nat} {a t : Bytes} (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "key") t))) :
    ((¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
        ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨-, hcase⟩ := hs.2.1 rfl
  rcases hcase with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨k, R, sn, s, supi, idHN, sqn, rfl, hsub, hk, hsn, hH, -, -, hnp⟩
  · exact .inl (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K (kseaf k R sn s) : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki)] at hkc
    rcases kseaf_corrupt hkc with ⟨r, hr⟩ | hp | hp | hkc'
    · exact .inl (.inr ⟨sn, r, hr, ri, hri, hsn⟩)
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
  · exact .inl (.inl hK)

/-- **Secrecy of a SUPI**: a known SUPI of a `Secret(_, 'supi', _)`: some channel was compromised, it was
    revealed (by itself, honest at the secret), or its home network's key was (by the network). -/
theorem secret_supi {i : Nat} {a t : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "supi") t))) :
    (((¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
          ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel")))) ∨
        ∃ X k r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "skHN", k⟫)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X s r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "supi", s⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨-, hcase⟩ := hs.2.2 rfl
  rcases hcase with ⟨X, r, hr⟩ | ⟨idHN, k, sqn, hsub, hso, hHs, hH⟩
  · exact .inl (.inl (.inr ⟨X, r, act_full hr⟩))
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hso.1), hso.2.1] at hkc
    rcases hkc with ⟨r, X, hr⟩ | ⟨X, r, hr⟩ | ⟨idHN', sk, hsa, hnk, r, X, hr⟩
    · obtain ⟨rr, hrr, -, hrev⟩ := act_inv hinv hr
      obtain ⟨-, -, -, -, hm1, -⟩ := hrev.2.1 t rfl
      exact .inr ⟨t, t, r, ⟨rr, hrr, hm1⟩, ri, hri, hHs⟩
    · exact .inl (.inl (.inr ⟨X, r, hr⟩))
    · obtain ⟨rr, hrr, -, hrev⟩ := act_inv hinv hr
      have hX := hrev.2.2 sk rfl
      obtain rfl := hnKey_unique hX hnk
      obtain rfl := subAt_hn hinv (lift_sub hsub) hsa
      exact .inl (.inr ⟨X, sk, r, hr, ri, hri, hH⟩)
  · exact .inl (.inl (.inl hK))

/-- **The agreements** of `commitOk`, at the commit: its `Running`, a reveal of a key by an honest party of
    the commit, or a compromise of the channels of one. -/
theorem commit_agree {i : Nat} {a b t : Bytes} {c : Bytes → Bytes → Bytes → Action}
    (hc : c = Action.Commit ∨ c = Action.CommitConf) (hi : ActionAt trP.erase i (LAction.user (c a b t))) :
    (∀ x, t = ⟪pub "HSS", pub "UE", ⟪pub "snname", x⟫⟫ ∨ t = ⟪pub "HSS", pub "UE", ⟪pub "supi", x⟫⟫ ∨
        t = ⟪pub "UE", pub "HSS", ⟪pub "supi", x⟫⟫ →
      (∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a t))) ∨
        ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∧
    (∀ x, t = ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", x⟫⟫ ∨ t = ⟪pub "SEAF", pub "HSS", ⟪pub "supi", x⟫⟫ →
      (∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a t))) ∨
        ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) := by
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b t ri.actions (trP.prefix i).erase := by
    rcases hc with rfl | rfl <;> exact hinvc
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hok.1 x hx with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩
  · rcases hok.2 x hx with ⟨j, hj⟩ | ⟨X, ⟨r, hr⟩, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

end Final

/-! ## The lemmas -/

/-- **`secrecy_ue_k_noKeyRev`**, with DyLean's methodology. -/
theorem secrecy_ue_k_noKeyRev_proof : secrecy_ue_k_noKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_k hinv hi

/-- **`secrecy_hss_k_noKeyRev`**, with DyLean's methodology. -/
theorem secrecy_hss_k_noKeyRev_proof : secrecy_hss_k_noKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_k hinv hi

/-- **`secrecy_hss_kseaf_noChanRev_noKeyRev`**, with DyLean's methodology. -/
theorem secrecy_hss_kseaf_noChanRev_noKeyRev_proof : secrecy_hss_kseaf_noChanRev_noKeyRev := by
  intro tr h _ _ idHN t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_key hinv hi

/-- **`secrecy_seaf_kseaf_noChanRev_noKeyRev`**, with DyLean's methodology. -/
theorem secrecy_seaf_kseaf_noChanRev_noKeyRev_proof : secrecy_seaf_kseaf_noChanRev_noKeyRev := by
  intro tr h _ _ idSN t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_key hinv hi

/-- **`secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with DyLean's methodology. -/
theorem secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_supi hinv hi

/-- **`secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with DyLean's methodology. -/
theorem secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_supi hinv hi

/-- **`secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with DyLean's methodology. -/
theorem secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_supi hinv hi

/-- **`noninjectiveagreement_hss_ue_snname_noKeyRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_hss_ue_snname_noKeyRev_proof : noninjectiveagreement_hss_ue_snname_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).1 t (.inl rfl)

/-- **`noninjectiveagreement_hss_ue_supi_noKeyRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_hss_ue_supi_noKeyRev_proof : noninjectiveagreement_hss_ue_supi_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).1 t (.inr (.inl rfl))

/-- **`noninjectiveagreement_ue_hss_supi_noKeyRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_ue_hss_supi_noKeyRev_proof : noninjectiveagreement_ue_hss_supi_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).1 t (.inr (.inr rfl))

/-- **`noninjectiveagreement_seaf_hss_kseaf_noChanRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_kseaf_noChanRev_proof : noninjectiveagreement_seaf_hss_kseaf_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).2 t (.inl rfl)

/-- **`noninjectiveagreement_seaf_hss_supi_noChanRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_supi_noChanRev_proof : noninjectiveagreement_seaf_hss_supi_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).2 t (.inr rfl)

/-- **`noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_proof : noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).2 t (.inl rfl)

/-- **`noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev`**, with DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev_proof : noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).2 t (.inr rfl)

end «5G_aka»
