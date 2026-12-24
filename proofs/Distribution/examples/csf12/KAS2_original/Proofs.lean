/-
  Design document §16 (D65, D66): `KAS_key_secrecy` of `examples/csf12/KAS2_original.spthy`
  (NIST's KAS2 key agreement in its original model, a restricted eCK), proven with Bob DyLean's
  methodology.

  The labels, usages and predicates:
  * long-term keys are corrupt once `LtkRev` of their agent is logged;
  * a session's random `m`, encrypted for the peer `P`, is corrupt once `EphkRev(m)` or `LtkRev(P)`
    is logged;
  * a stuck decryption `adec(c, k)` has the meet of the labels of `c` and `k` (D65): the attacker
    cannot build it without `k`;
  * `MAC` is a MAC whose predicate is the `Sid` of the session that MACs, for its message;
    `KDF` a key derivation whose label is corrupt also once a session that accepted the key
    revealed it.
  The key `KDF(<m1, m2, I, R, c1, c2>)` is known only if both randoms are, or a session that
  accepted it revealed it. If the test session's own `Match` has a matching session, the other
  random is that session's (or a stuck decryption, corrupt only with the actor's key), so the
  lemma's conditions on pairs of reveals exclude both being known; a revealed session with the
  same key is the test session or matching. Otherwise the test's MAC was made under a key that was
  corrupt when the test accepted, which needs a reveal that the lemma excludes when no session
  matches. A matching session for another `Match` of the test session is the same: the test
  session's `Match` actions are those of one rule instance (`match_same_event`, from `Linear` and
  the uniqueness of fresh values).

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `TraceDisjoint` (design document §17, item 1), for `match_same_event`;
  `BytesDisjoint` (§17, item 2) is not needed.
-/
import Distribution.examples.csf12.KAS2_original.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace KAS2_original

#tamarin_proof_traces roles [("MAC", Tamarin.Role.mac), ("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## One instance per session (D66) -/

/-- **The `Match` actions of a session are those of one rule instance**: an initiator's (of
    `Init_2`, which consumes the linear `Init_1` fact of its random, stored once) or a
    responder's (of `Resp_1`, which generates its random). -/
theorem match_same_event (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {i i' : Nat} {s ms ms' : Bytes}
    (h : ActionAt tr i (LAction.user (Action.Match s ms))) (h' : ActionAt tr i' (LAction.user (Action.Match s ms'))) :
    i = i' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ x ms0, ActionAt (build es) x (.user (Action.Match s ms0)) →
      (∃ pre σ hs, StepAt rules es pre Resp_1 σ hs ∧ x = pre.length + 1 ∧ s = freshValue (pre.length + 0) 32) ∨
      (∃ ri h0 pre0 σ0 hs0, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some h0 ∧
        StepAt rules es pre0 Init_1 σ0 hs0 ∧ h0 = pre0.length + Init_1.nFresh + 1 + 0 ∧ s = freshValue (pre0.length + 0) 32) := by
    intro x ms0 hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Register_pk] at hact
    · simp [Init_1] at hact
    · simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      have he : s = freshValue (pre.length + 0) 32 := by
        rcases hact with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact freshVec_get _ _ 0 (by decide)
      exact .inl ⟨pre, σ, hs, hstep, rfl, he⟩
    · simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl2 with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_1 σ.m1 σ.I σ.R σ.lkI σ.m1 σ.c1)), h1)
          (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init_1.injEq] at hf
            refine .inr ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.1]; try dsimp only [Init_1.c1, Init_1.m1]; rw [freshVec_get _ _ 0 (by decide)])
          | 1, _ => simp at hf
        · simp only [Resp_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp [Init_2] at hc hf
        · simp [Resp_2] at hc hf
        · simp [Sessk_reveal] at hc
        · simp [Ltk_reveal] at hc
        · simp [Ephk_reveal] at hc
    · simp [Resp_2] at hact
    · simp [Sessk_reveal] at hact
    · simp [Ltk_reveal] at hact
    · simp [Ephk_reveal] at hact
  rcases key i ms h with ⟨pre, σ, hs, hst, rfl, hs1⟩ | ⟨ri, h0, pre0, σ0, hs0, hri, hlin0, hst0, rfl, hs1⟩ <;>
    rcases key i' ms' h' with ⟨pre', σ', hs', hst', rfl, hs1'⟩ | ⟨ri', h0', pre0', σ0', hs0', hri', hlin0', hst0', rfl, hs1'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hs1.symm.trans hs1')
    rw [hp]
  · exact absurd (hs1.symm.trans hs1') (hst.fresh_ne rule_names_nodup hst0' (by decide) (by decide) (by decide))
  · exact absurd (hs1.symm.trans hs1') (hst0.fresh_ne rule_names_nodup hst' (by decide) (by decide) (by decide))
  · obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst0' (by decide) (by decide) (hs1.symm.trans hs1')
    rw [hp] at hlin0
    exact (hl i i' 0 0 _ ri ri' hri hri' hlin0 hlin0').1

/-! ## Labels, usages and the messages -/

/-- The label of `A`'s long-term keys: corrupt once `LtkRev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "KAS2Ltk", tag := "", data := some A }

/-- Corrupt once `EphkRev(s)` is logged. -/
def ephLabel (s : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev s))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The label of a session's random `s`, encrypted for the peer `P`: revealed, or decrypted with
    `P`'s key. -/
def mLabel (s P : Bytes) : Label := (ephLabel s).join (ltkLabel P)

def mUsage : Usage := { type := "KAS2Eph", tag := "", data := none }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop := ∃ j A B, ActionAt tr j (LAction.user (Action.Accept tid A B k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, A, B, h⟩ := h; ⟨j, A, B, actionAt_later hle h⟩

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

/-- An honest MAC: a responder's `<'Resp', R, I, c2, c1>` or an initiator's `<'Init', I, R, c1, c2>`,
    after its `Sid`. -/
def macOk (m : Bytes) (tr : ExecTrace) : Prop :=
  (∃ ss R I c2 c1 j, m = ⟪pub "Resp", R, I, c2, c1⟫ ∧
    ActionAt tr j (LAction.user (Action.Sid ss R I ⟪R, I, pub "Resp", c2, c1⟫))) ∨
  (∃ ss I R c1 c2 j, m = ⟪pub "Init", I, R, c1, c2⟫ ∧
    ActionAt tr j (LAction.user (Action.Sid ss I R ⟪I, R, pub "Init", c1, c2⟫)))

theorem macOk_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {m : Bytes} (h : macOk m tr1) : macOk m tr2 := by
  rcases h with ⟨ss, R, I, c2, c1, j, hm, hj⟩ | ⟨ss, I, R, c1, c2, j, hm, hj⟩
  · exact .inl ⟨ss, R, I, c2, c1, j, hm, actionAt_later hle hj⟩
  · exact .inr ⟨ss, I, R, c1, c2, j, hm, actionAt_later hle hj⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred _ m tr := macOk m tr.erase
  kdfLabel _ args := revLabel (node "KDF" args)
  destMeet f := f == "adec"

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ _ hle h
    exact macOk_later (Trace.erase.mono _ _ hle) h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr

/-- A session's random `m`, encrypted for `P`. -/
def mOk (m P : Bytes) (tr : ProofTrace) : Prop :=
  m.Invariant tr ∧ m.label tr = mLabel m P ∧ m.HasUsage mUsage tr

/-- `Sid(s, A, B, ms)`: `ms` contains `s` encrypted under a key of `B`. -/
def sidOk (s A B ms : Bytes) (tr : ProofTrace) : Prop :=
  ∃ c l, c = node "aenc" [s, node "pk" [l]] ∧ ltkOk l B tr ∧ mOk s B tr ∧
    (ms = ⟪A, B, pub "Init", c⟫ ∨ (∃ c2, ms = ⟪A, B, pub "Init", c, c2⟫) ∨
      ∃ c1, ms = ⟪A, B, pub "Resp", c, c1⟫)

/-- The actions of a responder's `Resp_1` instance. -/
def respActs (s R I c1 c2 : Bytes) : List (LAction Action) :=
  [LAction.user (Action.Sid s R I ⟪R, I, pub "Resp", c2, c1⟫),
   LAction.user (Action.Match s ⟪I, R, pub "Init", c1⟫),
   LAction.user (Action.Match s ⟪I, R, pub "Init", c1, c2⟫)]

/-- The initiator `s` accepted `k = KDF(<s, adec(c2, lkI), I, R, c1, c2>)`, in an instance with the
    actions `acts`, after checking the MAC of `<'Resp', R, I, c2, c1>` under `k`. -/
def accI (s I R k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ c1 c2 lkI, k = KDF(⟪s, adec(c2, lkI), I, R, c1, c2⟫) ∧
    mOk s R tr ∧ ltkOk lkI I tr ∧
    acts = [LAction.user (Action.Sid s I R ⟪I, R, pub "Init", c1, c2⟫),
      LAction.user (Action.Match s ⟪R, I, pub "Resp", c2, c1⟫), LAction.user (Action.Accept s I R k)] ∧
    (macOk ⟪pub "Resp", R, I, c2, c1⟫ tr.erase ∨ k.Publishable tr)

/-- The responder `s` accepted `k = KDF(<adec(c1, lkR), s, I, R, c1, c2>)`, after its `Resp_1`
    instance and checking the MAC of `<'Init', I, R, c1, c2>` under `k`. -/
def accR (s R I k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ c1 c2 lkR, k = KDF(⟪adec(c1, lkR), s, I, R, c1, c2⟫) ∧
    mOk s I tr ∧ ltkOk lkR R tr ∧ (∃ (j : Nat) (ri : RuleInstance Action), tr.erase.EventLoggedAt ri j ∧ ri.actions = respActs s R I c1 c2) ∧
    (macOk ⟪pub "Init", I, R, c1, c2⟫ tr.erase ∨ k.Publishable tr)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ ltkOk l A tr
    | .Init_1 m I R l m' c1 => ltkOk l I tr ∧ m' = m ∧ mOk m R tr ∧ ∃ lR, c1 = node "aenc" [m, node "pk" [lR]] ∧ ltkOk lR R tr
    | .Ephk s ek => ek = s ∧ ∃ P, mOk s P tr
    | .Resp_1 m2 I R lkR m1 m2' c1 c2 => m2' = m2 ∧ ltkOk lkR R tr ∧ m1 = adec(c1, lkR) ∧
        c1.Publishable tr ∧ mOk m2 I tr ∧ (∃ lI, c2 = node "aenc" [m2, node "pk" [lI]] ∧ ltkOk lI I tr) ∧
        ∃ (j : Nat) (ri : RuleInstance Action), tr.erase.EventLoggedAt ri j ∧ ri.actions = respActs m2 R I c1 c2
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "KDF" [x]) ∧ derived tr.erase tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | Init_1 m I R l m' c1 =>
      obtain ⟨hl, hm', hm, lR, hc, hlR⟩ := h
      exact ⟨lift3 hle hl, hm', lift3 hle hm, lR, hc, lift3 hle hlR⟩
    | Ephk s ek => obtain ⟨rfl, P, h⟩ := h; exact ⟨rfl, P, lift3 hle h⟩
    | Resp_1 m2 I R lkR m1 m2' c1 c2 =>
      obtain ⟨hm', hl, hm1, hc1, hm, ⟨lI, hc2, hlI⟩, j, ri, hj, hri⟩ := h
      exact ⟨hm', lift3 hle hl, hm1, Bytes.Publishable.mono_fast _ _ _ hle hc1, lift3 hle hm,
        ⟨lI, hc2, lift3 hle hlI⟩, j, ri, Trace.EventLoggedAt.mono ri j _ _ he hj, hri⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Sid s A B ms => sidOk s A B ms tr
    | .Accept s A B k => accI s A B k acts tr ∨ accR s A B k tr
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

/-- A decryption: the decrypted message, or a stuck decryption. -/
theorem adec_Invariant {c l : Bytes} {tr : ProofTrace} (hc : c.Publishable tr) (hl : l.Invariant tr) :
    adec(c, l).Invariant tr := by
  rcases app_adec sig_known rfl c l with ⟨m, hcm, hd⟩ | hd
  · rw [hd]; rw [hcm] at hc; exact (aenc_inv hc).1
  · rw [hd]; exact destructor_Invariant rfl (by simp [hc.1, hl])

/-- **A corrupt decryption** decrypts a corrupt message, or its key is corrupt (D65). -/
theorem adec_corrupt {c l : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : (adec(c, l).label tr).IsCorrupt trL) :
    (∃ x, c = node "aenc" [x, node "pk" [l]] ∧ (x.label tr).IsCorrupt trL) ∨ (l.label tr).IsCorrupt trL := by
  rcases app_adec sig_known rfl c l with ⟨m, hcm, hd⟩ | hd
  · rw [hd] at h; exact .inl ⟨m, hcm, h⟩
  · rw [hd, node_label_destMeet (by decide) rfl] at h
    simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at h
    exact .inr h.2.1

theorem aenc_publishable_m {m P l : Bytes} {tr : ProofTrace} (hm : mOk m P tr) (hl : ltkOk l P tr) :
    (node "aenc" [m, node "pk" [l]]).Publishable tr := by
  refine aenc_publishable hm.1 hl.1 (Bytes.wellFormed_of_invariant _ _ hl.1) (.inl ⟨?_, trivial⟩)
  rw [hm.2.1, hl.2.1]
  exact Label.join_canFlow_right _ _ _

theorem resp_ne_init : pub "Resp" ≠ pub "Init" := fun h => by have := pub_inj h; simp at this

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

theorem init1_ok : RuleInv Init_1 (fun σ _ => (fun v => mLabel v σ.R, mUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.lkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨lR, hpk, hlR⟩ := h2
  have hm : mOk fr[0] σ.R tr := hfr 0 (by decide)
  have hc : aenc(fr[0], σ.pkR).Publishable tr := by rw [ea, hpk]; exact aenc_publishable_m hm hlR
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_1, List.mem_singleton] at ha
    subst ha
    exact ⟨_, lR, by (try dsimp only [Init_1.c1, Init_1.m1]; rw [ea, hpk]), hlR, hm, .inl rfl⟩
  intro tr' hle _ _
  have hm' : mOk fr[0] σ.R tr' := lift3 hle hm
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact ⟨lift3 hle h1, rfl, hm', lR, by (try dsimp only [Init_1.c1, Init_1.m1]; rw [ea, hpk]), lift3 hle hlR⟩
    · exact ⟨rfl, σ.R, hm'⟩
  · intro m hm2
    simp only [Init_1, List.mem_singleton] at hm2
    subst hm2
    exact Bytes.Publishable.mono_fast _ _ _ hle hc⟩

theorem resp1_ok : RuleInvF Resp_1 (fun σ _ => (fun v => mLabel v σ.I, mUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  obtain ⟨-, hR, -, hI, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In σ.c1)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.lkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I σ.pkI))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨lI, hpk, hlI⟩ := h3
  have hm : mOk fr[0] σ.I tr := hfr 0 (by decide)
  have hc2 : aenc(fr[0], σ.pkI).Publishable tr := by rw [ea, hpk]; exact aenc_publishable_m hm hlI
  have hk : KDF(⟪adec(σ.c1, σ.lkR), fr[0], σ.I, σ.R, σ.c1,
      aenc(fr[0], σ.pkI)⟫).Invariant tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨adec_Invariant h1 h2.1, hm.1, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, h1.1, hc2.1⟩))
  have hmsg : ⟪pub "Resp", σ.R, σ.I, aenc(fr[0], σ.pkI), σ.c1⟫.Publishable tr :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ tr, isPub_publishable hR tr, isPub_publishable hI tr, hc2, h1⟩)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, lI, by (try dsimp only [Resp_1.c2, Resp_1.key, Resp_1.m1, Resp_1.m2, Resp_1.tagR]; rw [ea, hpk]), hlI, hm, .inr (.inr ⟨σ.c1, rfl⟩)⟩
    · trivial
    · trivial
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged ⟨_, hlog⟩
    (a := Action.Sid fr[0] σ.R σ.I ⟪σ.R, σ.I, pub "Resp", aenc(fr[0], σ.pkI), σ.c1⟫)
    (by simp only [Resp_1]; exact List.mem_cons_self)
  have he := Trace.erase.mono tr tr' hle
  have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨rfl, lift3 hle h2, rfl, Bytes.Publishable.mono_fast _ _ _ hle h1, lift3 hle hm,
        ⟨lI, by (try dsimp only [Resp_1.c2, Resp_1.key, Resp_1.m1, Resp_1.m2, Resp_1.tagR]; rw [ea, hpk]), lift3 hle hlI⟩, tr.length, _, hlog, by simp [Resp_1, mkInstance, respActs]⟩
    · exact ⟨rfl, σ.I, lift3 hle hm⟩
  · intro m hm2
    simp only [Resp_1, List.mem_singleton] at hm2
    subst hm2
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hc2, ?_⟩
    (try dsimp only [Resp_1.c2, Resp_1.key, Resp_1.m1, Resp_1.m2, Resp_1.tagR]; rw [eM])
    rw [ek] at hk'
    exact mac_publishable mac_role (by decide) hk' (Bytes.Publishable.mono_fast _ _ _ hle hmsg).1
      (.inl (.inl ⟨fr[0], σ.R, σ.I, _, σ.c1, j, rfl, hj⟩))⟩

theorem init2_ok : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hI, hR, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.m1 σ.I σ.R σ.lkI σ.m1 σ.c1))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hl, -, hm, lR, hc1, hlR⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.c2, app sig "MAC"
    [KDF(⟪σ.m1, adec(σ.c2, σ.lkI), σ.I, σ.R, σ.c1, σ.c2⟫),
      ⟪pub "Resp", σ.R, σ.I, σ.c2, σ.c1⟫]⟫)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h2
  have hc2 := tuple_args_publishable sig_known rfl h2 (by simp) σ.c2 (by simp)
  have hmac := tuple_args_publishable sig_known rfl h2 (by simp) _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  rw [eM, ek] at hmac
  have hmac' := mac_inv mac_role (by decide) hmac
  have hc1p : σ.c1.Publishable tr := by rw [hc1]; exact aenc_publishable_m hm hlR
  have hk : KDF(⟪σ.m1, adec(σ.c2, σ.lkI), σ.I, σ.R, σ.c1, σ.c2⟫).Invariant tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hm.1, adec_Invariant hc2 hl.1, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hc1p.1, hc2.1⟩))
  have hacc : accI σ.m1 σ.I σ.R KDF(⟪σ.m1, adec(σ.c2, σ.lkI), σ.I, σ.R, σ.c1, σ.c2⟫)
      ((Init_2.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.c1, σ.c2, σ.lkI, rfl, hm, hl, by simp [Init_2], by rw [ek]; exact hmac'⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.c1, lR, hc1, hlR, hm, .inr (.inl ⟨σ.c2, rfl⟩)⟩
    · trivial
    · exact .inl hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog
    (a := Action.Accept σ.m1 σ.I σ.R KDF(⟪σ.m1, adec(σ.c2, σ.lkI), σ.I, σ.R, σ.c1, σ.c2⟫))
    (by simp [Init_2])
  obtain ⟨j', hj'⟩ := actionAt_of_logged hlog
    (a := Action.Sid σ.m1 σ.I σ.R ⟪σ.I, σ.R, pub "Init", σ.c1, σ.c2⟫)
    (by simp only [Init_2]; exact List.mem_cons_self)
  have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_2, List.mem_singleton] at hc
    subst hc
    exact ⟨hk', ⟨_, ek _⟩, j, σ.I, σ.R, hj⟩
  · intro m hm2
    simp only [Init_2, List.mem_singleton] at hm2
    subst hm2
    (try dsimp only [Init_2.key, Init_2.m2, Init_2.tagI, Init_2.tagR]; rw [eM])
    rw [ek] at hk'
    have hmsg : ⟪pub "Init", σ.I, σ.R, σ.c1, σ.c2⟫.Publishable tr' :=
      Bytes.Publishable.mono_fast _ _ _ hle (tuple_publishable sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ tr, isPub_publishable hI tr, isPub_publishable hR tr, hc1p, hc2⟩))
    exact mac_publishable mac_role (by decide) hk' hmsg.1 (.inl (.inr ⟨σ.m1, σ.I, σ.R, σ.c1, σ.c2, j', rfl, hj'⟩))⟩

theorem resp2_ok : RuleInv Resp_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hI, hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Resp_1 σ.m2 σ.I σ.R σ.lkR σ.m1 σ.m2 σ.c1 σ.c2)))
    (by simp [Resp_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, hl, hm1, hc1, hm, ⟨lI, hc2, hlI⟩, jR, riR, hjR, hriR⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In MAC(KDF(⟪σ.m1, σ.m2, σ.I, σ.R, σ.c1, σ.c2⟫),
    ⟪pub "Init", σ.I, σ.R, σ.c1, σ.c2⟫))) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_In] at h2
  rw [eM, ek] at h2
  have hmac' := mac_inv mac_role (by decide) h2
  have hc2p : σ.c2.Publishable tr := by rw [hc2]; exact aenc_publishable_m hm hlI
  have hk : KDF(⟪σ.m1, σ.m2, σ.I, σ.R, σ.c1, σ.c2⟫).Invariant tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by rw [hm1]; exact adec_Invariant hc1 hl.1, hm.1, (isPub_publishable hI tr).1,
        (isPub_publishable hR tr).1, hc1.1, hc2p.1⟩))
  have hacc : accR σ.m2 σ.R σ.I KDF(⟪σ.m1, σ.m2, σ.I, σ.R, σ.c1, σ.c2⟫) tr :=
    ⟨hk, σ.c1, σ.c2, σ.lkR, by rw [hm1], hm, hl, ⟨jR, riR, hjR, hriR⟩, by rw [ek]; exact hmac'⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_2, List.mem_singleton] at ha
    subst ha
    exact .inr hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog
    (a := Action.Accept σ.m2 σ.R σ.I KDF(⟪σ.m1, σ.m2, σ.I, σ.R, σ.c1, σ.c2⟫)) (by simp [Resp_2])
  refine ⟨?_, by simp [Resp_2]⟩
  intro c hc
  simp only [Resp_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, ek _⟩, j, σ.R, σ.I, hj⟩⟩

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
  obtain ⟨hse, P, hl, hlab, -⟩ := h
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

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, init1_ok.toF⟩
  · exact ⟨_, resp1_ok⟩
  · exact ⟨_, init2_ok.toF⟩
  · exact ⟨_, resp2_ok.toF⟩
  · exact ⟨_, sessk_ok.toF⟩
  · exact ⟨_, ltk_ok.toF⟩
  · exact ⟨_, ephk_ok.toF⟩

/-! ## The lemma -/

/-- A component of a known key, corrupt with its label on the whole trace. -/
theorem comp_corrupt {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "KDF" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corrupt sig_known rfl hc d hd
  have hi := tuple_args_Invariant sig_known rfl (((node_Invariant_kdf kdf_role (by decide) _ _).1 h2) _
    (List.mem_singleton.2 rfl)) d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hi)] at h

theorem mOk_corrupt {trP : ProofTrace} {j : Nat} {m P : Bytes} (hm : mOk m P (trP.prefix j))
    (h : (m.label trP).IsCorrupt trP.erase) :
    (∃ i, ActionAt trP.erase i (LAction.user (Action.EphkRev m))) ∨
      ∃ i, ActionAt trP.erase i (LAction.user (Action.LtkRev P)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hm.1), hm.2.1] at h
  simp only [mLabel, Label.isCorrupt_join] at h
  exact h

theorem ltkOk_corrupt {trP : ProofTrace} {j : Nat} {l A : Bytes} (hl : ltkOk l A (trP.prefix j))
    (h : (l.label trP).IsCorrupt trP.erase) : ∃ i, ActionAt trP.erase i (LAction.user (Action.LtkRev A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hl.1), hl.2.1] at h
  exact h

/-- The two randoms of a key: if both are known, the lemma's conditions on a matching session
    `ss` are violated. -/
theorem combo {E : ExecTrace} {s ss A B : Bytes}
    (h1 : (∃ i, ActionAt E i (LAction.user (Action.EphkRev s))) ∨ ∃ i, ActionAt E i (LAction.user (Action.LtkRev B)))
    (h2 : (∃ i, ActionAt E i (LAction.user (Action.EphkRev ss))) ∨ ∃ i, ActionAt E i (LAction.user (Action.LtkRev A)))
    (hAs : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.LtkRev A)) ∧ ActionAt E i7 (LAction.user (Action.EphkRev s)))
    (hBss : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.LtkRev B)) ∧ ActionAt E i7 (LAction.user (Action.EphkRev ss)))
    (hAB : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.LtkRev A)) ∧ ActionAt E i7 (LAction.user (Action.LtkRev B)))
    (hss : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.EphkRev s)) ∧ ActionAt E i7 (LAction.user (Action.EphkRev ss))) :
    False := by
  rcases h1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases h2 with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact hss ⟨a, b, ha, hb⟩
  · exact hAs ⟨b, a, hb, ha⟩
  · exact hBss ⟨a, b, ha, hb⟩
  · exact hAB ⟨b, a, hb, ha⟩

/-- A revealed session with the test initiator's key: the test session, or a responder whose
    `Sid` matches the test's `Match`. -/
theorem rev_init {trP : ProofTrace} (hinv : trP.Invariant) {tid s A B lkI c1 c2 : Bytes}
    (hd : derived trP.erase tid (node "KDF" [⟪s, adec(c2, lkI), A, B, c1, c2⟫])) :
    tid = s ∨ ∃ j, ActionAt trP.erase j (LAction.user (Action.Sid tid B A ⟪B, A, pub "Resp", c2, c1⟫)) := by
  obtain ⟨j, A', B', rj, hrj, hmj⟩ := hd
  have hev : accI tid A' B' _ rj.actions (trP.prefix j) ∨ accR tid A' B' _ (trP.prefix j) :=
    Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
  rcases hev with ⟨-, c1', c2', l', hke, -⟩ | ⟨-, c1', c2', l', hke, -, -, ⟨jR, riR, hjR, hriR⟩, -⟩
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have := tuple_inj sig_known rfl (by simp) h'
    simp only [List.cons.injEq] at this
    exact .inl this.1.symm
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have := tuple_inj sig_known rfl (by simp) h'
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := this
    refine .inr ⟨jR, riR, Trace.EventLoggedAt.mono riR jR _ _ (prefix_erase_le trP j) hjR, ?_⟩
    rw [hriR]; simp [respActs]

/-- A revealed session with the test responder's key: the test session, or an initiator whose
    `Sid` matches the test's second `Match`. -/
theorem rev_resp {trP : ProofTrace} (hinv : trP.Invariant) {tid s A B lkR c1 c2 : Bytes}
    (hd : derived trP.erase tid (node "KDF" [⟪adec(c1, lkR), s, B, A, c1, c2⟫])) :
    tid = s ∨ ∃ j, ActionAt trP.erase j (LAction.user (Action.Sid tid B A ⟪B, A, pub "Init", c1, c2⟫)) := by
  obtain ⟨j, A', B', rj, hrj, hmj⟩ := hd
  have hev : accI tid A' B' _ rj.actions (trP.prefix j) ∨ accR tid A' B' _ (trP.prefix j) :=
    Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
  rcases hev with ⟨-, c1', c2', l', hke, -, -, hacts, -⟩ | ⟨-, c1', c2', l', hke, -⟩
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have := tuple_inj sig_known rfl (by simp) h'
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := this
    exact .inr ⟨j, rj, hrj, by rw [hacts]; simp⟩
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have := tuple_inj sig_known rfl (by simp) h'
    simp only [List.cons.injEq] at this
    exact .inl this.2.1.symm

/-- **`KAS_key_secrecy`**, proven with Bob DyLean's methodology. -/
theorem KAS_key_secrecy_proof : KAS_key_secrecy := by
  have hdj : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin _ ⟨i1, i2, s, A, B, k, hi, hK, hns, hmatch, hnomatch⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI s A B k ri.actions (trP.prefix i1) ∨ accR s A B k (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  have hpi := prefix_erase_le trP i1
  rcases hev with ⟨-, c1, c2, lkI, hke, hm, hl, hacts, hmac⟩ | ⟨-, c1, c2, lkR, hke, hm, hl, ⟨jR, riR, hjR, hriR⟩, hmac⟩
  · -- the test session is an initiator: its `Match` is in its own instance
    have hM : ActionAt trP.erase i1 (LAction.user (Action.Match s ⟪B, A, pub "Resp", c2, c1⟫)) :=
      ⟨ri, hri, by rw [hacts]; simp⟩
    -- a matching session for any `Match` of the test session matches this one
    have hown : (∃ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.Sid ss C D ms)) ∧
        ActionAt trP.erase i5 (LAction.user (Action.Match s ms))) →
        ∃ ss j, ActionAt trP.erase j (LAction.user (Action.Sid ss B A ⟪B, A, pub "Resp", c2, c1⟫)) := by
      rintro ⟨ss, i4, i5, C, D, ms, h4, h5⟩
      obtain rfl := match_same_event hdj h hlin h5 hM
      obtain ⟨ri5, hri5, hm5⟩ := h5
      obtain rfl := eventLoggedAt_unique hri5 hri
      rw [hacts] at hm5
      simp only [List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, reduceCtorEq, false_or,
        Action.Match.injEq, true_and] at hm5
      subst hm5
      obtain ⟨rs, hrs, hms⟩ := h4
      have hsid : sidOk ss C D ⟪B, A, pub "Resp", c2, c1⟫ (trP.prefix i4) :=
        Trace.eventInv_of_eventLoggedAt rs i4 trP hinv hrs _ hms
      obtain ⟨c, l, -, -, -, hf⟩ := hsid
      rcases hf with hf | ⟨c2', hf⟩ | ⟨c1', hf⟩
      · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
      · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
      · have := tuple_inj sig_known rfl (by simp) hf
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, -, -, -⟩ := this
        exact ⟨ss, i4, ⟨rs, hrs, hms⟩⟩
    by_cases hex : ∃ ss j, ActionAt trP.erase j (LAction.user (Action.Sid ss B A ⟪B, A, pub "Resp", c2, c1⟫))
    · -- a matching responder `ss`: the other random is `ss`'s, or the decryption is stuck
      obtain ⟨ss, j, hj⟩ := hex
      obtain ⟨-, hAs, hBss, hAB, hsss⟩ := hmatch ss j i1 B A _ ⟨hj, hM⟩
      obtain ⟨rs, hrs, hms⟩ := hj
      have hsid : sidOk ss B A ⟪B, A, pub "Resp", c2, c1⟫ (trP.prefix j) :=
        Trace.eventInv_of_eventLoggedAt rs j trP hinv hrs _ hms
      obtain ⟨c, l, hc, -, hmss, hf⟩ := hsid
      have hc2 : c2 = c := by
        rcases hf with hf | ⟨c2', hf⟩ | ⟨c1', hf⟩
        · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
        · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
        · have := tuple_inj sig_known rfl (by simp) hf
          simp only [List.cons.injEq, and_true] at this
          exact this.2.2.2.1
      obtain ⟨hk2, hkc⟩ := known_corrupt hinv hK
      rw [hke, ek] at hkc hk2
      rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, i, hi', hd⟩ | hargs
      · rcases rev_init hinv hd with rfl | ⟨j', hj'⟩
        · exact hns ⟨i, hi'⟩
        · exact (hmatch tid j' i1 B A _ ⟨hj', hM⟩).1 ⟨i, hi'⟩
      · have ht := hargs _ (List.mem_singleton.2 rfl)
        have h1 := comp_corrupt hk2 ht s (by simp)
        have h2 := comp_corrupt hk2 ht adec(c2, lkI) (by simp)
        refine combo (mOk_corrupt hm h1) ?_ hAs hBss hAB hsss
        rcases adec_corrupt h2 with ⟨x, hcx, hx⟩ | hlk
        · rw [hc2, hc] at hcx
          have := (node_inj hcx).2
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨rfl, -⟩ := this
          exact mOk_corrupt hmss hx
        · exact .inr (ltkOk_corrupt hl hlk)
    · -- no matching session: the test's MAC was made under a key corrupt at its acceptance
      have hnex := fun hm' => hex (hown hm')
      obtain ⟨hnE, hnB⟩ := hnomatch hnex
      rcases hmac with (⟨ss, R', I', c2', c1', j, hmsg, hj⟩ | ⟨ss, I', R', c1', c2', j, hmsg, -⟩) | hkp
      · have := tuple_inj sig_known rfl (by simp) hmsg
        simp only [List.cons.injEq, and_true, true_and] at this
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact hex ⟨ss, j, actionAt_later hpi hj⟩
      · have := tuple_inj sig_known rfl (by simp) hmsg
        simp only [List.cons.injEq] at this
        exact resp_ne_init this.1
      · have hc : (k.label (trP.prefix i1)).IsCorrupt (trP.prefix i1).erase := corrupt_of_canFlow hkp.2
        rw [hke, ek] at hc
        rcases kdf_corrupt kdf_role (by decide) hc with ⟨tid, i, hi', hd⟩ | hargs
        · rcases rev_init hinv (derived_later hpi hd) with rfl | ⟨j', hj'⟩
          · exact hns ⟨i, actionAt_later hpi hi'⟩
          · exact hex ⟨tid, j', hj'⟩
        · have hs := tuple_corrupt sig_known rfl (hargs _ (List.mem_singleton.2 rfl)) s (by simp)
          rw [hm.2.1] at hs
          simp only [mLabel, Label.isCorrupt_join] at hs
          rcases hs with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact hnE ⟨r, actionAt_later hpi hr⟩
          · rw [Trace.erase_prefix] at hr
            obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
            exact hnB ⟨r, hr', hlt⟩
  · -- the test session is a responder: its `Match` actions are in its `Resp_1` instance
    have hjR' := Trace.EventLoggedAt.mono riR jR _ _ hpi hjR
    have hM1 : ActionAt trP.erase jR (LAction.user (Action.Match s ⟪B, A, pub "Init", c1⟫)) :=
      ⟨riR, hjR', by rw [hriR]; simp [respActs]⟩
    have hM2 : ActionAt trP.erase jR (LAction.user (Action.Match s ⟪B, A, pub "Init", c1, c2⟫)) :=
      ⟨riR, hjR', by rw [hriR]; simp [respActs]⟩
    -- a matching session: an initiator `ss` whose `Sid` names `c1`
    have hown : ∀ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.Sid ss C D ms)) →
        ActionAt trP.erase i5 (LAction.user (Action.Match s ms)) →
        (ms = ⟪B, A, pub "Init", c1⟫ ∨ ms = ⟪B, A, pub "Init", c1, c2⟫) ∧
          ∀ x l, c1 = node "aenc" [x, node "pk" [l]] → x = ss ∧ mOk ss A (trP.prefix i4) := by
      intro ss i4 i5 C D ms h4 h5
      obtain rfl := match_same_event hdj h hlin h5 hM1
      obtain ⟨ri5, hri5, hm5⟩ := h5
      obtain rfl := eventLoggedAt_unique hri5 hjR'
      rw [hriR] at hm5
      simp only [respActs, List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, reduceCtorEq, false_or,
        Action.Match.injEq, true_and] at hm5
      obtain ⟨rs, hrs, hms⟩ := h4
      have hsid : sidOk ss C D ms (trP.prefix i4) := Trace.eventInv_of_eventLoggedAt rs i4 trP hinv hrs _ hms
      obtain ⟨c, l, hc, -, hmss, hf⟩ := hsid
      refine ⟨hm5, ?_⟩
      intro x l' hcx
      rcases hm5 with rfl | rfl <;> rcases hf with hf | ⟨c2', hf⟩ | ⟨c1', hf⟩
      · have := tuple_inj sig_known rfl (by simp) hf
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, -, rfl⟩ := this
        rw [hc] at hcx
        have := (node_inj hcx).2
        simp only [List.cons.injEq, and_true] at this
        exact ⟨this.1.symm, hmss⟩
      · have := tuple_fourth_pair hf
        rw [hcx] at this
        exact absurd (node_inj this).1 (by decide)
      · exact absurd (tuple_third (by simp) (by simp) hf).symm resp_ne_init
      · have := tuple_fourth_pair hf.symm
        rw [hc] at this
        exact absurd (node_inj this).1 (by decide)
      · have := tuple_inj sig_known rfl (by simp) hf
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, -, rfl, -⟩ := this
        rw [hc] at hcx
        have := (node_inj hcx).2
        simp only [List.cons.injEq, and_true] at this
        exact ⟨this.1.symm, hmss⟩
      · exact absurd (tuple_third (by simp) (by simp) hf).symm resp_ne_init
    by_cases hex : ∃ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.Sid ss C D ms)) ∧
        ActionAt trP.erase i5 (LAction.user (Action.Match s ms))
    · obtain ⟨ss, i4, i5, C, D, ms, h4, h5⟩ := hex
      obtain ⟨-, hAs, hBss, hAB, hsss⟩ := hmatch ss i4 i5 C D ms ⟨h4, h5⟩
      obtain ⟨-, hx⟩ := hown ss i4 i5 C D ms h4 h5
      obtain ⟨hk2, hkc⟩ := known_corrupt hinv hK
      rw [hke, ek] at hkc hk2
      rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, i, hi', hd⟩ | hargs
      · rcases rev_resp hinv hd with rfl | ⟨j', hj'⟩
        · exact hns ⟨i, hi'⟩
        · exact (hmatch tid j' jR B A _ ⟨hj', hM2⟩).1 ⟨i, hi'⟩
      · have ht := hargs _ (List.mem_singleton.2 rfl)
        have h1 := comp_corrupt hk2 ht s (by simp)
        have h2 := comp_corrupt hk2 ht adec(c1, lkR) (by simp)
        refine combo (mOk_corrupt hm h1) ?_ hAs hBss hAB hsss
        rcases adec_corrupt h2 with ⟨x, hcx, hxc⟩ | hlk
        · obtain ⟨rfl, hmss⟩ := hx x lkR hcx
          exact mOk_corrupt hmss hxc
        · exact .inr (ltkOk_corrupt hl hlk)
    · obtain ⟨hnE, hnB⟩ := hnomatch hex
      rcases hmac with (⟨ss, R', I', c2', c1', j, hmsg, -⟩ | ⟨ss, I', R', c1', c2', j, hmsg, hj⟩) | hkp
      · have := tuple_inj sig_known rfl (by simp) hmsg
        simp only [List.cons.injEq] at this
        exact resp_ne_init this.1.symm
      · have := tuple_inj sig_known rfl (by simp) hmsg
        simp only [List.cons.injEq, and_true, true_and] at this
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact hex ⟨ss, j, jR, B, A, _, actionAt_later hpi hj, hM2⟩
      · have hc : (k.label (trP.prefix i1)).IsCorrupt (trP.prefix i1).erase := corrupt_of_canFlow hkp.2
        rw [hke, ek] at hc
        rcases kdf_corrupt kdf_role (by decide) hc with ⟨tid, i, hi', hd⟩ | hargs
        · rcases rev_resp hinv (derived_later hpi hd) with rfl | ⟨j', hj'⟩
          · exact hns ⟨i, actionAt_later hpi hi'⟩
          · exact hex ⟨tid, j', jR, B, A, _, hj', hM2⟩
        · have hs := tuple_corrupt sig_known rfl (hargs _ (List.mem_singleton.2 rfl)) s (by simp)
          rw [hm.2.1] at hs
          simp only [mLabel, Label.isCorrupt_join] at hs
          rcases hs with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact hnE ⟨r, actionAt_later hpi hr⟩
          · rw [Trace.erase_prefix] at hr
            obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
            exact hnB ⟨r, hr', hlt⟩

end KAS2_original
