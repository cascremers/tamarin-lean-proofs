/-
  The lemmas `entity_authentication` and `device_authentication` of
  `thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_EA.spthy`,
  proven with DyLean's methodology, without hypotheses, as `OTPoverSMS_EA`'s
  (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_EA/Proofs.lean`).

  The server sends a fresh `r` encrypted under the key `kDS` it shares with the device of its
  human; the device forwards `otpw(r)` on a secure channel; a human sends it to the server with
  the password. `kDS` is secret (`Label.secret`), with a usage that names the device; the
  encryption predicate of such a key: the plaintext is a fresh value with the label `otpLabel D`
  (corrupt once, after its generation, the device acted and then a human of the device acted).
  `otpw(r)` has the meet of `r`'s label and the public label.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Cronto_EA

#tamarin_proof_traces

/-! ## Labels and predicates -/

/-- `B` acts as a human at `j`. -/
def humanAct (B : Bytes) (j : Nat) (trL : ExecTrace) : Prop :=
  ActionAt trL j (LAction.user (Action.H B)) ∨ ∃ x, ActionAt trL j (LAction.user (Action.H_role B x))

theorem humanAct_later {B : Bytes} {j : Nat} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : humanAct B j tr1) :
    humanAct B j tr2 :=
  h.imp (actionAt_later hle) (fun ⟨x, hx⟩ => ⟨x, actionAt_later hle hx⟩)

/-- The label of a one-time password `v` sent to the device `D`: corrupt once, after `v` was
    generated, `D` acted and then a human of `D` acted. -/
def otpLabel (D v : Bytes) : Label where
  IsCorrupt trL := ∃ t j j' H', v = freshAt t ∧ t < j ∧ j < j' ∧ ActionAt trL j (LAction.user (Action.D D)) ∧
    humanAct H' j' trL ∧ ∃ l, ActionAt trL l (LAction.user (Action.Device H' D))
  isCorrupt_mono _ _ hle := fun ⟨t, j, j', H', hv, h1, h2, hD, hh, l, hl⟩ =>
    ⟨t, j, j', H', hv, h1, h2, actionAt_later hle hD, humanAct_later hle hh, l, actionAt_later hle hl⟩

/-- The usage of a key shared with the device `D`. -/
def kdsUsage (D : Bytes) : Usage := { type := "CrontoKDS", tag := "", data := some D }

theorem kdsUsage_inj {D D' : Bytes} (h : kdsUsage D = kdsUsage D') : D = D' := by
  simp only [kdsUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

instance preds : AppPreds where
  encPred u m tr := ∀ D, u = kdsUsage D → ∃ t, m = freshAt t ∧ m.WellFormed tr ∧ m.label tr = otpLabel D m
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h D hu
    obtain ⟨t, hm, hwf, hl⟩ := h D hu
    exact ⟨t, hm, Bytes.WellFormed.mono m tr1 tr2 hle hwf, by rw [← Bytes.label.mono m tr1 tr2 hle hwf]; exact hl⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `x` is corrupt once `B` acts as a human after now. -/
def leakOn (B x : Bytes) (tr : ProofTrace) : Prop :=
  ∀ trL, tr.erase ≤ trL → ∀ j, tr.length ≤ j → humanAct B j trL → (x.label tr).IsCorrupt trL

theorem leakOn_later {B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hwf : x.WellFormed tr1)
    (h : leakOn B x tr1) : leakOn B x tr2 := by
  intro trL hL j hj hh
  rw [← Bytes.label.mono x tr1 tr2 hle hwf]
  exact h trL (Trace.le_trans _ _ _ (Trace.erase.mono tr1 tr2 hle) hL) j
    (Nat.le_trans (Trace.length.mono tr1 tr2 hle) hj) hh

theorem leakOn_pub {B x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : leakOn B x tr :=
  fun trL hL _ _ _ => h.2 trL hL (Label.isCorrupt_pub _)

/-- A value on a confidential channel to `B` (none in this protocol): publishable. -/
def confOk (_B x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr

theorem confOk_later {B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (_hi : x.Invariant tr1)
    (h : confOk B x tr1) : confOk B x tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

/-- A key shared with the device `D`: secret, with a usage that names `D`. -/
def keyOk (D k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (kdsUsage D) tr

theorem keyOk_later {D k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk D k tr1) : keyOk D k tr2 :=
  lift3 hle h

/-- The server `S` with human `H` and device `D` holds the one-time password `m`, generated just
    before the event that logged `Sstart(S)`. -/
def s3Ok (S H D m : Bytes) (tr : ProofTrace) : Prop :=
  (∃ l, ActionAt tr.erase l (LAction.user (Action.Device H D))) ∧ m.Invariant tr ∧ m.label tr = otpLabel D m ∧
    ∃ (t0 : Nat) (ri : RuleInstance Action), m = freshAt t0 ∧ tr.erase.EventLoggedAt ri (t0 + 1) ∧
      ri.actions = [LAction.user (Action.Sstart S)]

theorem s3Ok_later {S H D m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : s3Ok S H D m tr1) :
    s3Ok S H D m tr2 := by
  obtain ⟨⟨l, hl⟩, hi, hlab, t0, ri, hm, hri, hacts⟩ := h
  have he := Trace.erase.mono tr1 tr2 hle
  exact ⟨⟨l, actionAt_later he hl⟩, Bytes.Invariant.mono_fast _ tr1 tr2 hle hi,
    by rw [← Bytes.label.mono m tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hlab,
    t0, ri, hm, Trace.EventLoggedAt.mono ri _ _ _ he hri, hacts⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .HK _ _ x => x.Publishable tr
    | .Out_S _ B _ x => x.Invariant tr ∧ leakOn B x tr
    | .Sec _ B _ x => x.Invariant tr ∧ leakOn B x tr
    | .In_S _ B _ x => x.Invariant tr ∧ leakOn B x tr
    | .Out_C _ B _ x => x.Invariant tr ∧ confOk B x tr
    | .Conf B _ x => x.Invariant tr ∧ confOk B x tr
    | .In_C _ B _ x => x.Invariant tr ∧ confOk B x tr
    | .Out_A _ _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .Auth _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .In_A _ _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .Password _ _ p => p.Publishable tr
    | .SymKey D _ k => keyOk D k tr
    | .AgSt_D0 D _ t => ∀ H k, t = ⟪H, k⟫ →
        (∃ l, ActionAt tr.erase l (LAction.user (Action.Device H D))) ∧ keyOk D k tr
    | .AgSt_S0 _ _ t => ∀ H D p idH k, t = ⟪H, D, p, idH, k⟫ →
        (∃ l, ActionAt tr.erase l (LAction.user (Action.Device H D))) ∧ keyOk D k tr
    | .AgSt_S3 S _ t => ∀ H D p idH k r, t = ⟪H, D, p, idH, k, r⟫ → s3Ok S H D r tr
    | .AgSt_H0 _ _ t => ∀ D P S p idH, t = ⟪D, P, S, p, idH⟫ → p.Publishable tr
    | .AgSt_H1 _ _ t => ∀ D P S p idH, t = ⟪D, P, S, p, idH⟫ → p.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | HK _ _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | Out_S _ B _ x =>
      exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1,
        leakOn_later hle (Bytes.wellFormed_of_invariant _ _ h.1) h.2⟩
    | Sec _ B _ x =>
      exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1,
        leakOn_later hle (Bytes.wellFormed_of_invariant _ _ h.1) h.2⟩
    | In_S _ B _ x =>
      exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1,
        leakOn_later hle (Bytes.wellFormed_of_invariant _ _ h.1) h.2⟩
    | Out_C _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, confOk_later hle h.1 h.2⟩
    | Conf B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, confOk_later hle h.1 h.2⟩
    | In_C _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, confOk_later hle h.1 h.2⟩
    | Out_A _ _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Auth _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | In_A _ _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Password _ _ p => exact Bytes.Publishable.mono_fast p tr1 tr2 hle h
    | SymKey D _ k => exact keyOk_later hle h
    | AgSt_D0 D _ t =>
      intro H k ht
      obtain ⟨⟨l, hl⟩, hk⟩ := h H k ht
      exact ⟨⟨l, actionAt_later he hl⟩, keyOk_later hle hk⟩
    | AgSt_S0 _ _ t =>
      intro H D p idH k ht
      obtain ⟨⟨l, hl⟩, hk⟩ := h H D p idH k ht
      exact ⟨⟨l, actionAt_later he hl⟩, keyOk_later hle hk⟩
    | AgSt_S3 S _ t => exact fun H D p idH k r ht => s3Ok_later hle (h H D p idH k r ht)
    | AgSt_H0 _ _ t => exact fun D P S p idH ht => Bytes.Publishable.mono_fast p tr1 tr2 hle (h D P S p idH ht)
    | AgSt_H1 _ _ t => exact fun D P S p idH ht => Bytes.Publishable.mono_fast p tr1 tr2 hle (h D P S p idH ht)

/-- The server's commitment: its one-time value `m` (of its code), generated just before
    `Sstart(S)`, is corrupt, and its human has the device `D`. -/
def commitOk (S H m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ (D : Bytes) (t0 : Nat) (ri : RuleInstance Action), (∃ l, ActionAt tr.erase l (LAction.user (Action.Device H D))) ∧ m = freshAt t0 ∧
    tr.erase.EventLoggedAt ri (t0 + 1) ∧ ri.actions = [LAction.user (Action.Sstart S)] ∧
    (otpLabel D m).IsCorrupt tr.erase

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Commit S H _ => ∃ c, commitOk S H c tr
    | .CommitCA S H => ∃ c, commitOk S H c tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

theorem eotpw (xs : List Bytes) : app sig "otpw" xs = node "otpw" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem epw (xs : List Bytes) : app sig "pw" xs = node "pw" xs := app_free sig_known rfl (by decide)

theorem otpw_role : AppRoles.role "otpw" = none := by decide
theorem otpw_priv : AppRoles.priv "otpw" = false := by decide

theorem otpw_shape (c : Bytes) : shape "otpw" [c] = .other := by
  unfold shape
  simp [reserved, destructors, Semantics.Signature.dhSyms, otpw_role, otpw_priv]

/-- `otpw(c)` has the meet of `c`'s label and the public label. -/
theorem otpw_corrupt {c : Bytes} {tr : ProofTrace} {trL : ExecTrace} :
    ((node "otpw" [c]).label tr).IsCorrupt trL ↔ (c.label tr).IsCorrupt trL := by
  rw [node_label]
  unfold labelRule
  simp only [show ¬ ("otpw" ∈ destructors ∨ "otpw" = "pk") from by decide, ↓reduceIte, otpw_shape]
  simp [Label.isCorrupt_meet, Label.isCorrupt_pub]

theorem otpw_inv {c : Bytes} {tr : ProofTrace} (h : c.Invariant tr) : (node "otpw" [c]).Invariant tr :=
  node_Invariant_other (otpw_shape c) (by simpa using h)

/-- A secret key is not publishable. -/
theorem secret_usage {D k : Bytes} {tr : ProofTrace} (h : keyOk D k tr) : k.usage tr = kdsUsage D := by
  obtain ⟨-, hl, hu | hu⟩ := h
  · exact hu
  · rw [hl] at hu; exact (secret_not_pub hu).elim

/-! ## The rules keep the invariant -/

/-- Rules whose events need nothing, with fresh values in clear. -/
theorem fresh_pub {n : Nat} {fr : Vector Bytes n} {tr tr' : ProofTrace} (hle : tr ≤ tr')
    (hfr : ∀ i (hi : i < n), fr[i].Invariant tr ∧ fr[i].label tr = Label.pub ∧ fr[i].HasUsage Usage.nothing tr)
    (i : Nat) (hi : i < n) : fr[i].Publishable tr' := by
  have h := lift3 hle (hfr i hi)
  exact ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

/-- A human's action at the event of a step: what was on a secure channel to them becomes
    publishable. -/
theorem leak_pub {B x : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (hi : x.Invariant tr) (hl : leakOn B x tr)
    (hH : humanAct B tr.length tr'.erase) : x.Publishable tr' := by
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hi, ?_⟩
  rw [← Bytes.label.mono x tr tr' hle (Bytes.wellFormed_of_invariant _ _ hi)]
  intro trL hL _
  exact hl trL (Trace.le_trans _ _ _ (Trace.erase.mono tr tr' hle) hL) tr.length (Nat.le_refl _) (humanAct_later hL hH)

theorem h_fresh_ok : RuleInvF H_fresh (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_fresh, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_fresh]⟩
  intro c hc
  simp only [H_fresh, List.mem_singleton] at hc
  subst hc
  exact fresh_pub hle hfr 0 (by decide)⟩

theorem h_send_ok : RuleInvF H_send (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨-, h1, -⟩ := hwf
  have hk := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_send, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨by simp [H_send], ?_⟩
  intro o ho
  simp only [H_send, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable h1 tr', Bytes.Publishable.mono_fast _ tr tr' hle hk⟩)⟩

theorem h_receive_ok : RuleInvF H_receive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.In ⟪σ.«x.1», σ.«x.2»⟫)) (by simp [H_receive])
  simp only [Prem.fact, stateInv_In] at hk
  have hx := tuple_args_publishable sig_known rfl hk (by simp) σ.«x.2» (by simp)
  refine ⟨by simp [eventInv_mkInstance, H_receive, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_receive]⟩
  intro c hc
  simp only [H_receive, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ tr tr' hle hx⟩

theorem h_send_s_ok : RuleInvF H_send_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_send_S, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_send_S]⟩
  intro c hc
  simp only [H_send_S, List.mem_singleton] at hc
  subst hc
  have hp := Bytes.Publishable.mono_fast _ tr tr' hle hk
  exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem h_receive_s_ok : RuleInvF H_receive_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H σ.«x.1» σ.«x.2»))) (by simp [H_receive_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase := .inl (actionAt_of_loggedAt hlog (by simp [H_receive_S]))
  refine ⟨?_, by simp [H_receive_S]⟩
  intro c hc
  simp only [H_receive_S, List.mem_singleton] at hc
  subst hc
  exact leak_pub hle hk.1 hk.2 hH⟩

theorem h_send_s2_ok : RuleInvF H_send_S2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S2])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S2])
  simp only [Prem.fact, stateInv_user] at hx hy
  refine ⟨by simp [eventInv_mkInstance, H_send_S2, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_send_S2]⟩
  intro c hc
  simp only [H_send_S2, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy⟩)
  exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem h_send_s3_ok : RuleInvF H_send_S3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S3])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S3])
  have hz := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«z.1» σ.«z.2»))) (by simp [H_send_S3])
  simp only [Prem.fact, stateInv_user] at hx hy hz
  refine ⟨by simp [eventInv_mkInstance, H_send_S3, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_send_S3]⟩
  intro c hc
  simp only [H_send_S3, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2», σ.«z.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy,
      Bytes.Publishable.mono_fast _ tr tr' hle hz⟩)
  exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem h_send_s4_ok : RuleInvF H_send_S4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S4])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S4])
  have hz := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«z.1» σ.«z.2»))) (by simp [H_send_S4])
  have hw := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«w.1» σ.«w.2»))) (by simp [H_send_S4])
  simp only [Prem.fact, stateInv_user] at hx hy hz hw
  refine ⟨by simp [eventInv_mkInstance, H_send_S4, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_send_S4]⟩
  intro c hc
  simp only [H_send_S4, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2», σ.«z.2», σ.«w.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy,
      Bytes.Publishable.mono_fast _ tr tr' hle hz, Bytes.Publishable.mono_fast _ tr tr' hle hw⟩)
  exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem h_receive_s2_ok : RuleInvF H_receive_S2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H ⟪σ.«x.1», σ.«y.1»⟫
    ⟪σ.«x.2», σ.«y.2»⟫))) (by simp [H_receive_S2])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S2, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase := .inl (actionAt_of_loggedAt hlog (by simp [H_receive_S2]))
  have hp := tuple_args_publishable sig_known rfl (leak_pub hle hk.1 hk.2 hH) (by simp)
  refine ⟨?_, by simp [H_receive_S2]⟩
  intro c hc
  simp only [H_receive_S2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hp _ (by simp)
  · exact hp _ (by simp)⟩

theorem h_receive_s4_ok : RuleInvF H_receive_S4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H ⟪σ.«x.1», σ.«y.1», σ.«z.1», σ.«v.1»⟫
    ⟪σ.«x.2», σ.«y.2», σ.«z.2», σ.«v.2»⟫))) (by simp [H_receive_S4])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S4, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase := .inl (actionAt_of_loggedAt hlog (by simp [H_receive_S4]))
  have hp := tuple_args_publishable sig_known rfl (leak_pub hle hk.1 hk.2 hH) (by simp)
  refine ⟨?_, by simp [H_receive_S4]⟩
  intro c hc
  simp only [H_receive_S4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact hp _ (by simp)
  · exact hp _ (by simp)
  · exact hp _ (by simp)
  · exact hp _ (by simp)⟩

theorem chanout_s_ok : RuleInvF ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.xn σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ChanOut_S]⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact (factInv.inv_later (Fact.Out_S σ.A σ.B σ.xn σ.x) tr tr' hle hk : _)⟩

theorem chanin_s_ok : RuleInvF ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.xn σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ChanIn_S]⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact (factInv.inv_later (Fact.Sec σ.A σ.B σ.xn σ.x) tr tr' hle hk : _)⟩

theorem chanout_c_ok : RuleInvF ChanOut_C (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.Out_C σ.A σ.B σ.xn σ.x))) (by simp [ChanOut_C])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, ChanOut_C, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ChanOut_C]⟩
  intro c hc
  simp only [ChanOut_C, List.mem_singleton] at hc
  subst hc
  exact (factInv.inv_later (Fact.Out_C σ.A σ.B σ.xn σ.x) tr tr' hle hk : _)⟩

theorem chanin_c_ok : RuleInvF ChanIn_C (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Conf σ.B σ.xn σ.x))) (by simp [ChanIn_C])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, ChanIn_C, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ChanIn_C]⟩
  intro c hc
  simp only [ChanIn_C, List.mem_singleton] at hc
  subst hc
  exact (factInv.inv_later (Fact.Conf σ.B σ.xn σ.x) tr tr' hle hk : _)⟩

theorem chanin_cadv_ok : RuleInvF ChanIn_CAdv (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.xn, σ.x⟫)) (by simp [ChanIn_CAdv])
  simp only [Prem.fact, stateInv_In] at hk
  have hx := tuple_args_publishable sig_known rfl hk (by simp) σ.x (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_CAdv, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ChanIn_CAdv]⟩
  intro c hc
  simp only [ChanIn_CAdv, List.mem_singleton] at hc
  subst hc
  have hp := Bytes.Publishable.mono_fast _ tr tr' hle hx
  exact ⟨hp.1, hp⟩⟩

theorem chanout_a_ok : RuleInvF ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨hA, hB, -⟩ := hwf
  have hk := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.B σ.xn σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hxn := Bytes.Publishable.mono_fast _ tr tr' hle hk.1
  have hx := Bytes.Publishable.mono_fast _ tr tr' hle hk.2
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [ChanOut_A, List.mem_singleton] at hc
    subst hc
    exact ⟨hxn, hx⟩
  · intro o ho
    simp only [ChanOut_A, List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨isPub_publishable hA tr', isPub_publishable hB tr', hxn, hx⟩)⟩

theorem chanin_a_ok : RuleInvF ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.xn σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [ChanIn_A]⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hk.1, Bytes.Publishable.mono_fast _ tr tr' hle hk.2⟩⟩

theorem password_ok : RuleInvF passworddistribution (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, passworddistribution, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [passworddistribution]⟩
  intro c hc
  simp only [passworddistribution, List.mem_singleton] at hc
  subst hc
  exact fresh_pub hle hfr 0 (by decide)⟩

theorem symkey_ok : RuleInvF sharedsecretkey (fun σ _ => (fun _ => Label.secret, kdsUsage σ.X)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, sharedsecretkey, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [sharedsecretkey]⟩
  intro c hc
  simp only [sharedsecretkey, List.mem_singleton] at hc
  subst hc
  exact lift3 hle (hfr 0 (by decide))⟩

theorem setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨hH, hS, -, hD, -, hidH, hP⟩ := hwf
  have hpw := hprems (Prem.persistent (LFact.user (Fact.Password σ.H σ.S σ.pw))) (by simp [Setup])
  have hk := hprems (Prem.persistent (LFact.user (Fact.SymKey σ.D σ.S σ.kDS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hpw hk
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hdev : ActionAt tr'.erase tr.length (LAction.user (Action.Device σ.H σ.D)) :=
    actionAt_of_loggedAt hlog (by simp [Setup])
  have hk' := keyOk_later hle hk
  have hpp : (node "pw" [σ.pw]).Publishable tr' :=
    node_publishable (by simpa using Bytes.Publishable.mono_fast _ tr tr' hle hpw)
  refine ⟨?_, by simp [Setup]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro H k ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨⟨_, hdev⟩, hk'⟩
  · intro H D p idH k ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -, -, rfl⟩ := this
    exact ⟨⟨_, hdev⟩, hk'⟩
  · exact isPub_publishable hD tr'
  · exact isPub_publishable hP tr'
  · exact isPub_publishable hS tr'
  · rw [epw]; exact hpp
  · exact isPub_publishable hidH tr'
  · intro D P S p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, -⟩ := this
    rw [epw]; exact hpp⟩

theorem d4_ok : RuleInvF D_4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D (pub "D_0") ⟪σ.H, σ.kDS⟫))) (by simp [D_4])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨l, hl⟩, hk⟩ := h1 σ.H σ.kDS rfl
  have h2 := hprems (Prem.linear (LFact.In senc(σ.r, σ.kDS))) (by simp [D_4])
  simp only [Prem.fact, stateInv_In, esenc] at h2
  obtain ⟨hri, henc⟩ := senc_inv h2
  have hr : ∃ t, σ.r = freshAt t ∧ σ.r.label tr = otpLabel σ.D σ.r := by
    rcases henc with ⟨-, hp⟩ | ⟨-, hkp⟩
    · obtain ⟨t, ht, -, hlab⟩ := hp σ.D (secret_usage hk)
      exact ⟨t, ht, hlab⟩
    · have hf := hkp.2
      rw [hk.2.1] at hf
      exact (secret_not_pub hf).elim
  obtain ⟨t, ht, hlab⟩ := hr
  refine ⟨by simp [eventInv_mkInstance, D_4, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hD : ActionAt tr'.erase tr.length (LAction.user (Action.D σ.D)) := actionAt_of_loggedAt hlog (by simp [D_4])
  have hlen : tr.length < tr'.length := by
    have := Trace.lt_length_of_eventLoggedAt _ _ _ hlog
    rwa [Trace.length_erase] at this
  refine ⟨?_, by simp [D_4]⟩
  intro c hc
  simp only [D_4, List.mem_singleton] at hc
  subst hc
  rw [eotpw]
  refine ⟨otpw_inv (Bytes.Invariant.mono_fast _ tr tr' hle hri), ?_⟩
  intro trL hL j' hj' hh
  have hwf := Bytes.wellFormed_of_invariant _ _ hri
  rw [otpw_corrupt, ← Bytes.label.mono _ tr tr' hle hwf, hlab]
  have htl : t < tr.length := by rw [ht] at hwf; exact freshAt_wellFormed hwf
  exact ⟨t, tr.length, j', σ.H, ht, htl, by omega, actionAt_later hL hD, hh, l,
    actionAt_later (Trace.le_trans _ _ _ (Trace.erase.mono tr tr' hle) hL) hl⟩⟩

theorem s2_ok : RuleInvF S_2 (fun σ _ => (fun v => otpLabel σ.D v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S (pub "S_0")
    ⟪σ.H, σ.D, pw(σ.pw), σ.idH, σ.kDS⟫))) (by simp [S_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨l, hl⟩, hk⟩ := h1 σ.H σ.D _ σ.idH σ.kDS rfl
  refine ⟨by simp [eventInv_mkInstance, S_2, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  obtain ⟨hoi, hol, -⟩ := lift3 hle (hfr 0 (by decide))
  obtain ⟨-, hof⟩ := hfresh 0 (by decide)
  have hoi0 := (hfr 0 (by decide)).1
  have hlen : 1 ≤ tr.length := by
    have hwf := Bytes.wellFormed_of_invariant _ _ hoi0
    rw [hof] at hwf
    have := freshAt_wellFormed hwf
    omega
  have ht0 : fr[0] = freshAt (tr.length - 1) := by rw [hof]; rfl
  have hlog' : tr'.erase.EventLoggedAt (mkInstance S_2.name (S_2.actions σ fr) (S_2.prems σ fr) hs)
      (tr.length - 1 + 1) := by rw [Nat.sub_add_cancel hlen]; exact hlog
  have hl' := actionAt_later (Trace.erase.mono tr tr' hle) hl
  have hk' := keyOk_later hle hk
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_2, List.mem_singleton] at hc
    subst hc
    intro H D p idH k r ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -, -, -, rfl⟩ := this
    exact ⟨⟨_, hl'⟩, hoi, hol, tr.length - 1, _, ht0, hlog', by simp [mkInstance, S_2]⟩
  · intro o ho
    simp only [S_2, List.mem_singleton] at ho
    subst ho
    rw [esenc]
    refine senc_publishable hoi hk'.1 (.inl ⟨?_, ?_⟩)
    · rw [hk'.2.1]
      intro trL _ h
      exact (Label.not_isCorrupt_secret trL h).elim
    · intro D hu
      obtain rfl := kdsUsage_inj ((secret_usage hk').symm.trans hu)
      exact ⟨_, ht0, Bytes.wellFormed_of_invariant _ _ hoi, hol⟩⟩

theorem s7_ok : RuleInvF S_7 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S3 σ.S (pub "S_3")
    ⟪σ.H, σ.D, pw(σ.pw), σ.idH, σ.kDS, σ.r⟫))) (by simp [S_7])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hdev, -, hlab, t0, ri, hm, hri, hacts⟩ := h1 σ.H σ.D _ σ.idH σ.kDS σ.r rfl
  have h2 := hprems (Prem.linear (LFact.In ⟪pw(σ.pw), otpw(σ.r)⟫)) (by simp [S_7])
  simp only [Prem.fact, stateInv_In, eotpw] at h2
  have hcp := tuple_args_publishable sig_known rfl h2 (by simp) (node "otpw" [σ.r]) (by simp)
  have hcor : (otpLabel σ.D σ.r).IsCorrupt tr.erase := by
    rw [← hlab, ← otpw_corrupt]; exact corrupt_of_canFlow hcp.2
  have hok : commitOk σ.S σ.H σ.r tr := ⟨σ.D, t0, ri, hdev, hm, hri, hacts, hcor⟩
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [S_7], by simp [S_7]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [S_7, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨_, hok⟩
  · exact ⟨_, hok⟩⟩

theorem h1_ok : RuleInvF H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H (pub "H_0")
    ⟪σ.D, σ.P, σ.S, pw(σ.pw), σ.idH⟫))) (by simp [H_1])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := h0 _ _ _ _ _ rfl
  obtain ⟨-, -, -, hS, -, hidH⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hpw' := Bytes.Publishable.mono_fast _ tr tr' hle hpw
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [H_1, List.mem_singleton] at hc
    subst hc
    intro D P S p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, -⟩ := this
    exact hpw'
  · intro o ho
    simp only [H_1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨tuple_pub (by simp) ?_, tuple_pub (by simp) ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, pub_publishable _ _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨isPub_publishable hS tr', isPub_publishable hidH tr'⟩⟩

theorem h5_ok : RuleInvF H_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H (pub "H_1")
    ⟪σ.D, σ.P, σ.S, pw(σ.pw), σ.idH⟫))) (by simp [H_5])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := h0 _ _ _ _ _ rfl
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H (pub "otpw") σ.otpw))) (by simp [H_5])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_5, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hH : humanAct σ.H tr.length tr'.erase :=
    .inr ⟨pub "5", actionAt_of_loggedAt hlog (by simp [H_5])⟩
  refine ⟨by simp [H_5], ?_⟩
  intro o ho
  simp only [H_5, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨tuple_pub (by simp) ?_, tuple_pub (by simp) ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_publishable _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hpw, leak_pub hle hk.1 hk.2 hH⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h_fresh_ok⟩
  · exact ⟨_, h_send_ok⟩
  · exact ⟨_, h_receive_ok⟩
  · exact ⟨_, h_send_s_ok⟩
  · exact ⟨_, h_receive_s_ok⟩
  · exact ⟨_, h_send_s2_ok⟩
  · exact ⟨_, h_send_s3_ok⟩
  · exact ⟨_, h_send_s4_ok⟩
  · exact ⟨_, h_receive_s2_ok⟩
  · exact ⟨_, h_receive_s4_ok⟩
  · exact ⟨_, chanout_s_ok⟩
  · exact ⟨_, chanin_s_ok⟩
  · exact ⟨_, chanout_c_ok⟩
  · exact ⟨_, chanin_c_ok⟩
  · exact ⟨_, chanin_cadv_ok⟩
  · exact ⟨_, chanout_a_ok⟩
  · exact ⟨_, chanin_a_ok⟩
  · exact ⟨_, password_ok⟩
  · exact ⟨_, symkey_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, d4_ok⟩
  · exact ⟨_, s2_ok⟩
  · exact ⟨_, s7_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, h5_ok⟩

/-! ## The lemmas -/

/-- What a commitment at `k` gives: `Sstart(S)` at `i`, then `D(D)` at `j`, then a human of `D`
    at `j'`, before `k`, with `Device(H, D)`. -/
theorem commit_order {trP : ProofTrace} {S H m : Bytes} {k : Nat}
    (hok : commitOk S H m (trP.prefix k)) :
    ∃ D i j j' H', ActionAt trP.erase i (LAction.user (Action.Sstart S)) ∧
      ActionAt trP.erase j (LAction.user (Action.D D)) ∧ humanAct H' j' trP.erase ∧ i < j ∧ j < j' ∧ j' < k ∧
      (∃ l, ActionAt trP.erase l (LAction.user (Action.Device H D))) ∧
      (∃ l, ActionAt trP.erase l (LAction.user (Action.Device H' D))) := by
  obtain ⟨D, t0, r0, ⟨l, hl⟩, hm, hr0, hacts, t, j, j', H', ht, htj, hjj, hD, hh, l', hl'⟩ := hok
  rw [Trace.erase_prefix] at hl hr0 hD hh hl'
  obtain rfl := freshAt_inj (hm.symm.trans ht)
  have hpre : trP.erase.prefix k ≤ trP.erase := Trace.prefix_le _ k
  have hr0' := Trace.EventLoggedAt.mono r0 _ _ _ hpre hr0
  obtain ⟨-, hD'⟩ := actionAt_prefix hD
  have hj' : j' < k := by
    rcases hh with h | ⟨x, h⟩
    · exact (actionAt_prefix h).1
    · exact (actionAt_prefix h).1
  have hne : j ≠ t0 + 1 := by
    rintro rfl
    obtain ⟨ri, hri, hmem⟩ := hD'
    obtain rfl := eventLoggedAt_unique hri hr0'
    rw [hacts] at hmem
    simp at hmem
  refine ⟨D, t0 + 1, j, j', H', ⟨r0, hr0', by rw [hacts]; simp⟩, hD', humanAct_later hpre hh, by omega, hjj, hj',
    ⟨l, (actionAt_prefix hl).2⟩, ⟨l', (actionAt_prefix hl').2⟩⟩

/-- **`entity_authentication`**, proven with DyLean's methodology: the `otpw(r)` the server
    received was corrupt, so after `Sstart(S)` a human of the device acted, who is the
    server's human (`Device`). -/
theorem entity_authentication_proof : entity_authentication := by
  intro tr h _ hres S m k hk
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hk
  have hev := Trace.eventInv_of_eventLoggedAt ri k trP hinv hri _ hmem
  change ∃ c, commitOk S (pub "Human") c (trP.prefix k) at hev
  obtain ⟨c, hev⟩ := hev
  obtain ⟨D, i, j, j', H', hi, -, hh, hij, hjj, hjk, ⟨l, hl⟩, ⟨l', hl'⟩⟩ := commit_order hev
  obtain rfl := hres.2.2.2.1 H' (pub "Human") D l' l ⟨hl', hl⟩
  rcases hh with h | ⟨x, h⟩
  · exact .inl ⟨i, j', hi, h, by omega, hjk⟩
  · exact .inr ⟨x, i, j', hi, h, by omega, hjk⟩

/-- **`device_authentication`**, proven with DyLean's methodology: after `Sstart(S)` the
    device of the server's human acted. -/
theorem device_authentication_proof : device_authentication := by
  intro tr h _ _ S k hk
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hk
  have hev := Trace.eventInv_of_eventLoggedAt ri k trP hinv hri _ hmem
  change ∃ m, commitOk S (pub "Human") m (trP.prefix k) at hev
  obtain ⟨m, hev⟩ := hev
  obtain ⟨D, i, j, j', H', hi, hD, -, hij, hjj, hjk, ⟨l, hl⟩, -⟩ := commit_order hev
  exact ⟨D, i, j, l, hi, hD, hij, by omega, hl⟩

end Cronto_EA
