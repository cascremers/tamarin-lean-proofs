/-
  Design document §16 (D64): `KAS1_key_secrecy` of `examples/csf12/KAS1.spthy` (NIST's KAS1 key
  agreement, the initiator's view, with reveals of session keys, long-term keys and the
  initiator's ephemeral key), proven with Bob DyLean's methodology.

  The labels, usages and predicates:
  * long-term keys are corrupt once `LtkRev` of their agent is logged;
  * the initiator's `m1`, encrypted for the peer `R`, is corrupt once `EphkRev(m1)` or `LtkRev(R)`
    is logged; the responder's nonce `m2` is public;
  * `MAC` is a MAC whose predicate is a responder's `SidR(m2, R, I, <R, I, 'Resp', m2, c1>)` for
    the message `<'KC_1_V', R, I, m2, c1>`; `KDF` a key derivation whose label is corrupt also once a
    session that derived the key revealed it.
  The test's key is `KDF(<m1, I, R, nonceB, c1>)`. If a responder session matches the test, the
  lemma excludes the reveal of `R`'s key, so `m1` is secret, and a revealed session with the same
  key is the test session or a matching responder. If none does, the test's MAC was made by the
  attacker, with a key already corrupt when the test accepted: `m1` revealed, or `R`'s key revealed
  before, which the lemma excludes.

  No hypotheses: the protocol has no Diffie-Hellman values, and no case needs two values told apart.
-/
import Distribution.examples.csf12.KAS1.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace KAS1

#tamarin_proof_traces roles [("MAC", Tamarin.Role.mac), ("KDF", Tamarin.Role.kdf)]

/-! ## Labels, usages and the messages -/

/-- The label of `A`'s long-term keys: corrupt once `LtkRev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "KAS1Ltk", tag := "", data := some A }

/-- Corrupt once `EphkRev(s)` is logged. -/
def ephLabel (s : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev s))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The label of an initiator's `m1` for the peer `R`: revealed, or decrypted with `R`'s key. -/
def mLabel (s R : Bytes) : Label := (ephLabel s).join (ltkLabel R)

def mUsage : Usage := { type := "KAS1Eph", tag := "", data := none }

/-- The session `tid` derived the key `k`: an initiator's acceptance, or a responder's step. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop :=
  (∃ j I R, ActionAt tr j (LAction.user (Action.Accept tid I R k))) ∨
    ∃ j R I c1 l, ActionAt tr j (LAction.user (Action.SidR tid R I ⟪R, I, pub "Resp", tid, c1⟫)) ∧
      k = KDF(⟪adec(c1, l), I, R, tid, c1⟫)

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k := by
  rcases h with ⟨j, I, R, h⟩ | ⟨j, R, I, c1, l, h, hk⟩
  · exact .inl ⟨j, I, R, actionAt_later hle h⟩
  · exact .inr ⟨j, R, I, c1, l, actionAt_later hle h, hk⟩

/-- Corrupt once a session that derived the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

/-- A responder's MAC: `<'KC_1_V', R, I, m2, c1>` after its `SidR`. -/
def macOk (m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ ss R I c1 j, m = ⟪pub "KC_1_V", R, I, ss, c1⟫ ∧
    ActionAt tr j (LAction.user (Action.SidR ss R I ⟪R, I, pub "Resp", ss, c1⟫))

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred _ m tr := macOk m tr.erase
  kdfLabel _ args := revLabel (node "KDF" args)

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ _ hle ⟨ss, R, I, c1, j, hm, hj⟩
    exact ⟨ss, R, I, c1, j, hm, actionAt_later (Trace.erase.mono _ _ hle) hj⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr

/-- An initiator's `m1` for the peer `R`. -/
def mOk (m R : Bytes) (tr : ProofTrace) : Prop :=
  m.Invariant tr ∧ m.label tr = mLabel m R ∧ m.HasUsage mUsage tr

/-- The initiator `s` accepted `k = KDF(<s, I, R, nonceB, c1>)`, after logging its `Match` and
    checking the MAC of `<'KC_1_V', R, I, nonceB, c1>` under `k`. -/
def accI (s I R k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ nonceB c1, k = KDF(⟪s, I, R, nonceB, c1⟫) ∧ mOk s R tr ∧
    LAction.user (Action.Match s ⟪R, I, pub "Resp", nonceB, c1⟫) ∈ acts ∧
    (macOk ⟪pub "KC_1_V", R, I, nonceB, c1⟫ tr.erase ∨ k.Publishable tr)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ ltkOk l A tr
    | .Init_1 m I R l m' c1 => ltkOk l I tr ∧ m' = m ∧ mOk m R tr ∧ c1.Invariant tr
    | .Ephk s ek => ek = s ∧ ∃ R, mOk s R tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "KDF" [x]) ∧ derived tr.erase tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | Init_1 m I R l m' c1 =>
      exact ⟨lift3 hle h.1, h.2.1, lift3 hle h.2.2.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.2.2⟩
    | Ephk s ek => obtain ⟨rfl, R, h⟩ := h; exact ⟨rfl, R, lift3 hle h⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept s I R k => accI s I R k acts tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem eM (xs : List Bytes) : app sig "MAC" xs = node "MAC" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem mac_role : AppRoles.role "MAC" = some .mac := rfl
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl

theorem kdf_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : KDF(x).Invariant tr := by
  rw [ek]; exact (node_Invariant_kdf kdf_role (by decide) _ _).2 (by simpa using hx)

/-- The key of a responder's step: `adec(c1, lkR)` is the decrypted `m1`, or a stuck decryption. -/
theorem adec_Invariant {c l : Bytes} {tr : ProofTrace} (hc : c.Publishable tr) (hl : l.Invariant tr) :
    adec(c, l).Invariant tr := by
  rcases app_adec sig_known rfl c l with ⟨m, hcm, hd⟩ | hd
  · rw [hd]; rw [hcm] at hc; exact (aenc_inv hc).1
  · rw [hd]; exact (destructor_publishable (by decide) rfl (by simp [hc.1, hl])).1

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 : ltkOk fr[0] σ.A tr' := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨fr[0], ep _, h0⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    (try dsimp only [Register_pk.ltkA, Register_pk.pkA]; rw [ep]); exact pk_publishable h0.1⟩

theorem init1_ok : RuleInv Init_K1_1 (fun σ _ => (fun v => mLabel v σ.R, mUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.lkI))) (by simp [Init_K1_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [Init_K1_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨lR, hpk, hlR⟩ := h2
  have hm : mOk fr[0] σ.R tr := hfr 0 (by decide)
  have hc : aenc(fr[0], σ.pkR).Publishable tr := by
    rw [ea, hpk]
    refine aenc_publishable hm.1 hlR.1 (Bytes.wellFormed_of_invariant _ _ hlR.1) (.inl ⟨?_, trivial⟩)
    rw [hm.2.1, hlR.2.1]
    exact Label.join_canFlow_right _ _ _
  refine ⟨by simp [eventInv_mkInstance, Init_K1_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hm' : mOk fr[0] σ.R tr' := lift3 hle hm
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [Init_K1_1, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact ⟨lift3 hle h1, rfl, hm', Bytes.Invariant.mono_fast _ _ _ hle hc.1⟩
    · exact ⟨rfl, σ.R, hm'⟩
  · intro m hm2
    simp only [Init_K1_1, List.mem_singleton] at hm2
    subst hm2
    exact Bytes.Publishable.mono_fast _ _ _ hle hc⟩

theorem resp1_ok : RuleInv Resp_K1_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, hR, -, hI, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In σ.c1)) (by simp [Resp_K1_1])
  simp only [Prem.fact, stateInv_In] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.lkR))) (by simp [Resp_K1_1])
  simp only [Prem.fact, stateInv_user] at h2
  have h0 := hfr 0 (by decide)
  have hn : fr[0].Publishable tr := ⟨h0.1, by rw [h0.2.1]; exact Label.canFlow_refl _ _⟩
  have hk : KDF(⟪adec(σ.c1, σ.lkR), σ.I, σ.R, fr[0], σ.c1⟫).Invariant tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨adec_Invariant h1 h2.1, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, h0.1, h1.1⟩))
  have hmsg : ⟪pub "KC_1_V", σ.R, σ.I, fr[0], σ.c1⟫.Publishable tr :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ tr, isPub_publishable hR tr, isPub_publishable hI tr, hn, h1⟩)
  refine ⟨by simp [eventInv_mkInstance, Resp_K1_1, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog
    (a := Action.SidR fr[0] σ.R σ.I ⟪σ.R, σ.I, pub "Resp", fr[0], σ.c1⟫)
    (by simp only [Resp_K1_1]; exact List.mem_cons_self)
  have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_K1_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hk', ⟨_, ek _⟩, .inr ⟨j, σ.R, σ.I, σ.c1, σ.lkR, hj, rfl⟩⟩
  · intro m hm
    simp only [Resp_K1_1, List.mem_singleton] at hm
    subst hm
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hn, ?_⟩
    (try dsimp only [Resp_K1_1.key, Resp_K1_1.m1, Resp_K1_1.m2, Resp_K1_1.nonceB, Resp_K1_1.tagB]; rw [eM])
    rw [ek] at hk'
    exact mac_publishable mac_role (by decide) hk' (Bytes.Publishable.mono_fast _ _ _ hle hmsg).1
      (.inl ⟨fr[0], σ.R, σ.I, σ.c1, j, rfl, hj⟩)⟩

theorem init2_ok : RuleInv Init_K1_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hI, hR, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.m1 σ.I σ.R σ.lkI σ.m1 σ.c1))) (by simp [Init_K1_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, -, hm, hc1⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.nonceB, app sig "MAC"
    [KDF(⟪σ.m1, σ.I, σ.R, σ.nonceB, σ.c1⟫), ⟪pub "KC_1_V", σ.R, σ.I, σ.nonceB, σ.c1⟫]⟫))
    (by simp [Init_K1_2])
  simp only [Prem.fact, stateInv_In] at h2
  have hn := tuple_args_publishable sig_known rfl h2 (by simp) σ.nonceB (by simp)
  have hmac := tuple_args_publishable sig_known rfl h2 (by simp) _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  rw [eM, ek] at hmac
  have hmac' := mac_inv mac_role (by decide) hmac
  have hk : KDF(⟪σ.m1, σ.I, σ.R, σ.nonceB, σ.c1⟫).Invariant tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hm.1, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hn.1, hc1⟩))
  have hacc : accI σ.m1 σ.I σ.R KDF(⟪σ.m1, σ.I, σ.R, σ.nonceB, σ.c1⟫)
      ((Init_K1_2.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.nonceB, σ.c1, rfl, hm, by simp [Init_K1_2], by rw [ek]; exact hmac'⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_K1_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · trivial
    · exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog
    (a := Action.Accept σ.m1 σ.I σ.R KDF(⟪σ.m1, σ.I, σ.R, σ.nonceB, σ.c1⟫)) (by simp [Init_K1_2])
  refine ⟨?_, by simp [Init_K1_2]⟩
  intro c hc
  simp only [Init_K1_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, ek _⟩, .inl ⟨j, σ.I, σ.R, hj⟩⟩⟩

theorem sessk_ok : RuleInv Sessk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.tid σ.k))) (by simp [Sessk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessk_reveal], ?_⟩
  intro m hm
  simp only [Sessk_reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.tid) (by simp [Sessk_reveal])
  have he := Trace.erase.mono tr tr' hle
  rw [hkx, node_label_kdf kdf_role (by decide)]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "KDF" [x])).IsCorrupt trL
  rw [← hkx]
  exact ⟨σ.tid, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem ltk_ok : RuleInv Ltk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Ltk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.lkA))) (by simp [Ltk_reveal])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Ltk_reveal], ?_⟩
  intro m hm
  simp only [Ltk_reveal, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.A) (by simp [Ltk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem ephk_ok : RuleInv Ephk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Ephk σ.s σ.ek))) (by simp [Ephk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hse, R, hl, hlab, -⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Ephk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Ephk_reveal], ?_⟩
  intro m hm
  simp only [Ephk_reveal, List.mem_singleton] at hm
  subst hm
  rw [hse]
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.EphkRev σ.s) (by simp [Ephk_reveal])
  intro trL hleL _
  simp only [mLabel, Label.isCorrupt_join]
  exact .inl ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, init1_ok⟩
  · exact ⟨_, resp1_ok⟩
  · exact ⟨_, init2_ok⟩
  · exact ⟨_, sessk_ok⟩
  · exact ⟨_, ltk_ok⟩
  · exact ⟨_, ephk_ok⟩

/-! ## The lemma -/

/-- A revealed session that derived the test's key: the test session itself, or a responder with
    the test's `nonceB` and `c1`. -/
theorem rev_cases {trP : ProofTrace} (hinv : trP.Invariant) {tid s A B nonceB c1 : Bytes}
    (hd : derived trP.erase tid (node "KDF" [⟪s, A, B, nonceB, c1⟫])) :
    tid = s ∨ (tid = nonceB ∧ ∃ j, ActionAt trP.erase j (LAction.user (Action.SidR tid B A
      ⟪B, A, pub "Resp", tid, c1⟫))) := by
  rcases hd with ⟨j, I', R', rj, hrj, hmj⟩ | ⟨j, R', I', c1', l, hj, hk'⟩
  · have hev : accI tid I' R' _ rj.actions (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
    obtain ⟨-, n', c', hke, -⟩ := hev
    rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have := tuple_inj sig_known rfl (by simp) h'
    simp only [List.cons.injEq] at this
    exact .inl this.1.symm
  · rw [ek] at hk'
    have h' := (node_inj hk').2
    simp only [List.cons.injEq, and_true] at h'
    have := tuple_inj sig_known rfl (by simp) h'
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := this
    exact .inr ⟨rfl, j, hj⟩

/-- **`KAS1_key_secrecy`**, proven with Bob DyLean's methodology. -/
theorem KAS1_key_secrecy_proof : KAS1_key_secrecy := by
  intro tr h _ _ ⟨i1, i2, s, A, B, k, hi, hK, hns, hne, hmatch, hnomatch⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI s A B k ri.actions (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, nonceB, c1, hke, hm, hmact, hmac⟩ := hev
  have hM : ActionAt trP.erase i1 (LAction.user (Action.Match s ⟪B, A, pub "Resp", nonceB, c1⟫)) :=
    ⟨ri, hri, hmact⟩
  have hmw := Bytes.wellFormed_of_invariant _ _ hm.1
  by_cases hex : ∃ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.SidR ss C D ms)) ∧
      ActionAt trP.erase i5 (LAction.user (Action.Match s ms))
  · -- a matching session: `R`'s key is never revealed, so `m1` is secret
    obtain ⟨ss, i4, i5, C, D, ms, h4, h5⟩ := hex
    obtain ⟨-, hlB, -⟩ := hmatch ss i4 i5 C D ms ⟨h4, h5⟩
    obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
    rw [hke, ek] at hc hk2
    rcases kdf_corrupt kdf_role (by decide) hc with ⟨tid, i, hi', hd⟩ | hargs
    · rcases rev_cases hinv hd with rfl | ⟨rfl, j, hj⟩
      · exact hns ⟨i, hi'⟩
      · exact (hmatch tid j i1 B A _ ⟨hj, hM⟩).1 ⟨i, hi'⟩
    · have ht := hargs _ (List.mem_singleton.2 rfl)
      have hs := tuple_corrupt sig_known rfl ht s (by simp)
      have hsi : s.Invariant (trP.prefix i2) :=
        tuple_args_Invariant sig_known rfl (((node_Invariant_kdf kdf_role (by decide) _ _).1 hk2) _ (List.mem_singleton.2 rfl)) s (by simp)
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hsi), ← label_trP hmw, hm.2.1] at hs
      simp only [mLabel, Label.isCorrupt_join] at hs
      rcases hs with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact hne ⟨r, hr⟩
      · exact hlB ⟨r, hr⟩
  · -- no matching session: the test's MAC was not made by a responder, so its key was corrupt
    rcases hmac with ⟨ss, R', I', c1', j, hmsg, hj⟩ | hkp
    · have := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      exact hex ⟨_, j, i1, _, _, _, actionAt_later (prefix_erase_le trP i1) hj, hM⟩
    · have hc : (k.label (trP.prefix i1)).IsCorrupt (trP.prefix i1).erase := corrupt_of_canFlow hkp.2
      rw [hke, ek] at hc
      rcases kdf_corrupt kdf_role (by decide) hc with ⟨tid, i, hi', hd⟩ | hargs
      · rcases rev_cases hinv (derived_later (prefix_erase_le trP i1) hd) with rfl | ⟨rfl, j, hj⟩
        · exact hns ⟨i, actionAt_later (prefix_erase_le trP i1) hi'⟩
        · exact hex ⟨_, j, i1, _, _, _, hj, hM⟩
      · have ht := hargs _ (List.mem_singleton.2 rfl)
        have hs := tuple_corrupt sig_known rfl ht s (by simp)
        rw [hm.2.1] at hs
        simp only [mLabel, Label.isCorrupt_join] at hs
        rcases hs with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact hne ⟨r, actionAt_later (prefix_erase_le trP i1) hr⟩
        · rw [Trace.erase_prefix] at hr
          obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
          exact hnomatch hex ⟨r, hr', hlt⟩

end KAS1
