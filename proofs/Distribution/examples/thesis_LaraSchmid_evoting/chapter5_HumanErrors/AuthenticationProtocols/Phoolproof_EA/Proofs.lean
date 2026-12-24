/-
  Design document §16 (D70): the lemma `device_authentication` of
  `thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_EA.spthy`,
  proven with Bob DyLean's methodology, without hypotheses.

  The server signs a fresh challenge `chall` (`S_3`, logging `Sstart(S)`); the device of its human
  signs `<idH, chall>` with its long-term key (`D_5`, logging `D(D)`); the server checks it (`S_7`)
  before committing (`S_9`). The labels and predicates:
  * long-term keys are secret, with a usage that names their owner;
  * the signature predicate of `X`'s key: a signed `<idH, c>` was signed after `D(X)` was logged
    at a position after `c` was generated; or the signed value is a fresh atom (the challenge);
  * everything on the network channels, the secure channels included, is publishable here.
  The server's states record its human's device and key, and the step that generated `chall`;
  `S_7` receives the device's signature, so `D(D)` came after `chall`, and so after `Sstart(S)`
  (the event just after `chall`'s generation, whose only action it is).
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Phoolproof_EA

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels and predicates -/

/-- `B` acts as a human at `j`. -/
def humanAct (B : Bytes) (j : Nat) (trL : ExecTrace) : Prop :=
  ActionAt trL j (LAction.user (Action.H B)) ∨ ∃ x, ActionAt trL j (LAction.user (Action.H_role B x))

/-- The usage of `X`'s long-term key. -/
def ltkUsage (X : Bytes) : Usage := { type := "PhoolproofLtk", tag := "", data := some X }

theorem ltkUsage_inj {X Y : Bytes} (h : ltkUsage X = ltkUsage Y) : X = Y := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred u m tr := ∀ X, u = ltkUsage X →
    (∃ idH c, m = ⟪idH, c⟫ ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.D X)) ∧
      ∀ t, c = freshAt t → t < j) ∨ isFresh m = true
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    rcases h X hX with ⟨idH, c, hm, j, hj, ht⟩ | h
    · exact .inl ⟨idH, c, hm, j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj, ht⟩
    · exact .inr h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A value on a secure channel (here always publishable). -/
def leakOn (_B x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr

theorem leakOn_later {B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (_hwf : x.WellFormed tr1)
    (h : leakOn B x tr1) : leakOn B x tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

theorem leakOn_pub {B x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : leakOn B x tr := h

/-- A value on a confidential channel (none in this protocol): publishable. -/
def confOk (_B x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr

theorem confOk_later {B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (_hi : x.Invariant tr1)
    (h : confOk B x tr1) : confOk B x tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

/-- `X`'s long-term key: secret, with a usage that names `X`. -/
def keyOk (X k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (ltkUsage X) tr

theorem keyOk_later {X k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk X k tr1) : keyOk X k tr2 :=
  lift3 hle h

/-- The human `H` has the device `D`, whose public key `pkD` the server holds. -/
def devOk (H D pkD : Bytes) (tr : ProofTrace) : Prop :=
  (∃ l, ActionAt tr.erase l (LAction.user (Action.Device H D))) ∧ ∃ skD, pkD = node "pk" [skD] ∧ keyOk D skD tr

theorem devOk_later {H D pkD : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devOk H D pkD tr1) :
    devOk H D pkD tr2 := by
  obtain ⟨⟨l, hl⟩, skD, hp, hk⟩ := h
  exact ⟨⟨l, actionAt_later (Trace.erase.mono tr1 tr2 hle) hl⟩, skD, hp, keyOk_later hle hk⟩

/-- The challenge `c` of the server `S` was generated just before the event that logged
    `Sstart(S)`. -/
def startOk (S c : Bytes) (tr : ProofTrace) : Prop :=
  ∃ (t0 : Nat) (ri : RuleInstance Action), c = freshAt t0 ∧ tr.erase.EventLoggedAt ri (t0 + 1) ∧
    ri.actions = [LAction.user (Action.Sstart S)]

theorem startOk_later {S c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : startOk S c tr1) :
    startOk S c tr2 := by
  obtain ⟨t0, ri, hc, hri, hacts⟩ := h
  exact ⟨t0, ri, hc, Trace.EventLoggedAt.mono ri _ _ _ (Trace.erase.mono tr1 tr2 hle) hri, hacts⟩

/-- After the server's challenge `c`, the device `D` acted. -/
def deviceAfter (D c : Bytes) (tr : ProofTrace) : Prop :=
  ∃ j t0, c = freshAt t0 ∧ t0 < j ∧ ActionAt tr.erase j (LAction.user (Action.D D))

theorem deviceAfter_later {D c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : deviceAfter D c tr1) :
    deviceAfter D c tr2 := by
  obtain ⟨j, t0, hc, hlt, hj⟩ := h
  exact ⟨j, t0, hc, hlt, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩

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
    | .Ltk X k => keyOk X k tr
    | .Pk _ p => p.Publishable tr
    | .AgSt_D0 D _ t => ∀ H S k idH pkS, t = ⟪H, S, k, idH, pkS⟫ → keyOk D k tr
    | .AgSt_D2 D _ t => ∀ H S k idH pkS, t = ⟪H, S, k, idH, pkS⟫ → keyOk D k tr
    | .AgSt_S0 S _ t => ∀ H D pkD skS p idH, t = ⟪H, D, pkD, skS, p, idH⟫ →
        devOk H D pkD tr ∧ keyOk S skS tr
    | .AgSt_S4 S _ t => ∀ H D pkD skS p idH c, t = ⟪H, D, pkD, skS, p, idH, c⟫ →
        devOk H D pkD tr ∧ keyOk S skS tr ∧ startOk S c tr
    | .AgSt_S7 S _ t => ∀ H D pkD skS p idH c, t = ⟪H, D, pkD, skS, p, idH, c⟫ →
        devOk H D pkD tr ∧ startOk S c tr ∧ deviceAfter D c tr
    | .AgSt_H0 _ _ t => ∀ D P S p idH, t = ⟪D, P, S, p, idH⟫ → p.Publishable tr
    | .AgSt_H1 _ _ t => ∀ D P S p idH, t = ⟪D, P, S, p, idH⟫ → p.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | HK _ _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | Out_S _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Sec _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | In_S _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Out_C _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Conf B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | In_C _ B _ x => exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Out_A _ _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Auth _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | In_A _ _ xn x =>
      exact ⟨Bytes.Publishable.mono_fast xn tr1 tr2 hle h.1, Bytes.Publishable.mono_fast x tr1 tr2 hle h.2⟩
    | Password _ _ p => exact Bytes.Publishable.mono_fast p tr1 tr2 hle h
    | Ltk X k => exact keyOk_later hle h
    | Pk _ p => exact Bytes.Publishable.mono_fast p tr1 tr2 hle h
    | AgSt_D0 D _ t => exact fun H S k idH pkS ht => keyOk_later hle (h H S k idH pkS ht)
    | AgSt_D2 D _ t => exact fun H S k idH pkS ht => keyOk_later hle (h H S k idH pkS ht)
    | AgSt_S0 S _ t =>
      intro H D pkD skS p idH ht
      obtain ⟨h1, h2⟩ := h H D pkD skS p idH ht
      exact ⟨devOk_later hle h1, keyOk_later hle h2⟩
    | AgSt_S4 S _ t =>
      intro H D pkD skS p idH c ht
      obtain ⟨h1, h2, h3⟩ := h H D pkD skS p idH c ht
      exact ⟨devOk_later hle h1, keyOk_later hle h2, startOk_later hle h3⟩
    | AgSt_S7 S _ t =>
      intro H D pkD skS p idH c ht
      obtain ⟨h1, h2, h3⟩ := h H D pkD skS p idH c ht
      exact ⟨devOk_later hle h1, startOk_later hle h2, deviceAfter_later hle h3⟩
    | AgSt_H0 _ _ t => exact fun D P S p idH ht => Bytes.Publishable.mono_fast p tr1 tr2 hle (h D P S p idH ht)
    | AgSt_H1 _ _ t => exact fun D P S p idH ht => Bytes.Publishable.mono_fast p tr1 tr2 hle (h D P S p idH ht)

/-- The server's commitment: its human has the device `D`, which acted after `Sstart(S)`'s
    challenge. -/
def commitOk (S H : Bytes) (tr : ProofTrace) : Prop :=
  ∃ D c, (∃ l, ActionAt tr.erase l (LAction.user (Action.Device H D))) ∧ startOk S c tr ∧ deviceAfter D c tr

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .CommitCA S H => commitOk S H tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## The rules keep the invariant -/

theorem epw (xs : List Bytes) : app sig "pw" xs = node "pw" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem esign (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)

/-- A secret key's usage is the one it was given. -/
theorem secret_usage {X k : Bytes} {tr : ProofTrace} (h : keyOk X k tr) : k.usage tr = ltkUsage X := by
  obtain ⟨-, hl, hu | hu⟩ := h
  · exact hu
  · rw [hl] at hu; exact (secret_not_pub hu).elim

theorem fresh_pub {n : Nat} {fr : Vector Bytes n} {tr tr' : ProofTrace} (hle : tr ≤ tr')
    (hfr : ∀ i (hi : i < n), fr[i].Invariant tr ∧ fr[i].label tr = Label.pub ∧ fr[i].HasUsage Usage.nothing tr)
    (i : Nat) (hi : i < n) : fr[i].Publishable tr' := by
  have h := lift3 hle (hfr i hi)
  exact ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

/-- What was on a secure channel is publishable. -/
theorem leak_pub {B x : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (_hi : x.Invariant tr) (hl : leakOn B x tr)
    (_hH : humanAct B tr.length tr'.erase) : x.Publishable tr' :=
  Bytes.Publishable.mono_fast x tr tr' hle hl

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

theorem pki_ok : RuleInvF publickeyinfrastructure (fun σ _ => (fun _ => Label.secret, ltkUsage σ.X)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hk := lift3 hle (hfr 0 (by decide))
  have hpk : (node "pk" [fr[0]]).Publishable tr' := pk_publishable hk.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [publickeyinfrastructure, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hk
    · rw [epk]; exact hpk
  · intro o ho
    simp only [publickeyinfrastructure, List.mem_singleton] at ho
    subst ho
    rw [epk]; exact hpk⟩

theorem setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨hH, hS, -, -, hD, -, hidH, hP⟩ := hwf
  have hpw := hprems (Prem.persistent (LFact.user (Fact.Password σ.H σ.S σ.pw))) (by simp [Setup])
  have hkS := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.skS))) (by simp [Setup])
  have hkD := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.D σ.skD))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hpw hkS hkD
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hdev : ActionAt tr'.erase tr.length (LAction.user (Action.Device σ.H σ.D)) :=
    actionAt_of_loggedAt hlog (by simp [Setup])
  have hkS' := keyOk_later hle hkS
  have hkD' := keyOk_later hle hkD
  have hpp : (node "pw" [σ.pw]).Publishable tr' :=
    node_publishable (by simpa using Bytes.Publishable.mono_fast _ tr tr' hle hpw)
  refine ⟨?_, by simp [Setup]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro H S k idH pkS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, rfl, -⟩ := this
    exact hkD'
  · intro H D pkD skS p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := this
    exact ⟨⟨⟨_, hdev⟩, σ.skD, epk _, hkD'⟩, hkS'⟩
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

theorem d1_ok : RuleInvF D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D (pub "D_0")
    ⟪σ.H, σ.S, σ.skD, σ.idH, pk(σ.skS)⟫))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1
  have hk := h1 _ _ _ _ _ rfl
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D (pub "S") σ.S))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h2
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [D_1, List.mem_singleton] at hc
    subst hc
    intro H S k idH pkS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, rfl, -⟩ := this
    exact keyOk_later hle hk
  · intro o ho
    simp only [D_1, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ tr tr' hle h2.2⟩

theorem d5_ok : RuleInvF D_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨-, -, -, -, hidH, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D2 σ.D (pub "D_2")
    ⟪σ.H, σ.S, σ.skD, σ.idH, pk(σ.skS)⟫))) (by simp [D_5])
  simp only [Prem.fact, stateInv_user] at h1
  have hk := h1 _ _ _ _ _ rfl
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.chall, sign(σ.chall, σ.skS)⟫)) (by simp [D_5])
  simp only [Prem.fact, stateInv_In] at h2
  have hc := tuple_args_publishable sig_known rfl h2 (by simp) σ.chall (by simp)
  have hcwf := Bytes.wellFormed_of_invariant _ _ hc.1
  refine ⟨by simp [eventInv_mkInstance, D_5, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hD : ActionAt tr'.erase tr.length (LAction.user (Action.D σ.D)) := actionAt_of_loggedAt hlog (by simp [D_5])
  have hk' := keyOk_later hle hk
  have hc' := Bytes.Publishable.mono_fast _ tr tr' hle hc
  have hidp := isPub_publishable hidH tr'
  have hm : ⟪σ.idH, σ.chall⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hidp, hc'⟩)
  have hsig : (node "sign" [⟪σ.idH, σ.chall⟫, σ.skD]).Publishable tr' := by
    refine sign_publishable hm.1 hk'.1 (.inl ?_)
    intro X hX
    obtain rfl := ltkUsage_inj ((secret_usage hk').symm.trans hX)
    refine .inl ⟨σ.idH, σ.chall, rfl, tr.length, hD, fun t ht => ?_⟩
    rw [ht] at hcwf
    exact freshAt_wellFormed hcwf
  refine ⟨by simp [D_5], ?_⟩
  intro o ho
  simp only [D_5, List.mem_singleton] at ho
  subst ho
  rw [esign]
  exact tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hidp, hsig⟩)⟩

theorem s3_ok : RuleInvF S_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S (pub "S_0")
    ⟪σ.H, σ.D, pk(σ.skD), σ.skS, pw(σ.pw), σ.idH⟫))) (by simp [S_3])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hdev, hkS⟩ := h1 _ _ _ _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, S_3, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hcp := fresh_pub hle hfr 0 (by decide)
  obtain ⟨hcf, hof⟩ := hfresh 0 (by decide)
  have hoi0 := (hfr 0 (by decide)).1
  have hlen : 1 ≤ tr.length := by
    have hwf := Bytes.wellFormed_of_invariant _ _ hoi0
    rw [hof] at hwf
    have := freshAt_wellFormed hwf
    omega
  have ht0 : fr[0] = freshAt (tr.length - 1) := by rw [hof]; rfl
  have hlog' : tr'.erase.EventLoggedAt (mkInstance S_3.name (S_3.actions σ fr) (S_3.prems σ fr) hs)
      (tr.length - 1 + 1) := by rw [Nat.sub_add_cancel hlen]; exact hlog
  have hkS' := keyOk_later hle hkS
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_3, List.mem_singleton] at hc
    subst hc
    intro H D pkD skS p idH c ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := this
    exact ⟨devOk_later hle hdev, hkS', tr.length - 1, _, ht0, hlog', by simp [mkInstance, S_3]⟩
  · intro o ho
    simp only [S_3, List.mem_singleton] at ho
    subst ho
    rw [esign]
    have hsig : (node "sign" [fr[0], σ.skS]).Publishable tr' :=
      sign_publishable hcp.1 hkS'.1 (.inl fun X _ => .inr hcf)
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hcp, hsig⟩)⟩

theorem s7_ok : RuleInvF S_7 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S4 σ.S (pub "S_4")
    ⟪σ.H, σ.D, pk(σ.skD), σ.skS, pw(σ.pw), σ.idH, σ.chall⟫))) (by simp [S_7])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hdev, -, hst⟩ := h1 _ _ _ _ _ _ _ rfl
  obtain ⟨⟨l, hl⟩, skD, hpk, hkD⟩ := hdev
  rw [epk] at hpk
  obtain rfl : σ.skD = skD := by have := (node_inj hpk).2; simpa using this
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.idH, sign(⟪σ.idH, σ.chall⟫, σ.skD)⟫))
    (by simp [S_7])
  simp only [Prem.fact, stateInv_In, esign] at h2
  have hsig := tuple_args_publishable sig_known rfl h2 (by simp) (node "sign" [⟪σ.idH, σ.chall⟫, σ.skD])
    (by simp)
  obtain ⟨t0, ri, hc0, hri, hacts⟩ := hst
  have hafter : deviceAfter σ.D σ.chall tr := by
    rcases sign_inv hsig with hp | hkp
    · rw [secret_usage hkD] at hp
      rcases hp σ.D rfl with ⟨idH, c, he, j, hj, hlt⟩ | hf
      · have := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨-, rfl⟩ := this
        exact ⟨j, t0, hc0, hlt t0 hc0, hj⟩
      · rw [tuple_cons sig_known rfl] at hf
        simp [isFresh, bytes_disjoint.rnd_node] at hf
    · have hf := hkp.2
      rw [hkD.2.1] at hf
      exact (secret_not_pub hf).elim
  refine ⟨by simp [eventInv_mkInstance, S_7, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [S_7]⟩
  intro c hc
  simp only [S_7, List.mem_singleton] at hc
  subst hc
  intro H D pkD skS p idH c ht
  have := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl, rfl, -, -, -, rfl⟩ := this
  exact ⟨devOk_later hle ⟨⟨l, hl⟩, σ.skD, epk _, hkD⟩, startOk_later hle ⟨t0, ri, hc0, hri, hacts⟩,
    deviceAfter_later hle hafter⟩⟩

theorem s9_ok : RuleInvF S_9 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S7 σ.S (pub "S_7")
    ⟪σ.H, σ.D, pk(σ.skD), σ.skS, pw(σ.pw), σ.idH, σ.chall⟫))) (by simp [S_9])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨hdev, -⟩, hst, haft⟩ := h1 _ _ _ _ _ _ _ rfl
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [S_9], by simp [S_9]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [S_9, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact ⟨σ.D, σ.chall, hdev, hst, haft⟩⟩

theorem h1_ok : RuleInvF H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H (pub "H_0")
    ⟪σ.D, σ.P, σ.S, pw(σ.pw), σ.idH⟫))) (by simp [H_1])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := h0 _ _ _ _ _ rfl
  obtain ⟨-, -, -, hS, -, -⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hpw' := Bytes.Publishable.mono_fast _ tr tr' hle hpw
  refine ⟨?_, by simp [H_1]⟩
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · intro D P S p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, -⟩ := this
    exact hpw'
  · have hSp := isPub_publishable hS tr'
    exact ⟨hSp.1, hSp⟩⟩

theorem h8_ok : RuleInvF H_8 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H (pub "H_1")
    ⟪σ.D, σ.P, σ.S, pw(σ.pw), σ.idH⟫))) (by simp [H_8])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := h0 _ _ _ _ _ rfl
  obtain ⟨-, -, -, -, -, hidH⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, H_8, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨by simp [H_8], ?_⟩
  intro o ho
  simp only [H_8, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨tuple_pub (by simp) ?_, tuple_pub (by simp) ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_publishable _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hpw, isPub_publishable hidH tr'⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, d1_ok⟩
  · exact ⟨_, d5_ok⟩
  · exact ⟨_, s3_ok⟩
  · exact ⟨_, s7_ok⟩
  · exact ⟨_, s9_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, h8_ok⟩

/-! ## The lemma -/

/-- **`device_authentication`**, proven with Bob DyLean's methodology: the device signed the
    server's challenge after it was generated, so after `Sstart(S)`. -/
theorem device_authentication_proof : device_authentication := by
  intro tr h _ _ S k hk
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hk
  have hev := Trace.eventInv_of_eventLoggedAt ri k trP hinv hri _ hmem
  change commitOk S (pub "Human") (trP.prefix k) at hev
  obtain ⟨D, c, ⟨l, hl⟩, ⟨t0, r0, hc0, hr0, hacts⟩, j, t1, hc1, hlt, hj⟩ := hev
  rw [Trace.erase_prefix] at hl hr0 hj
  obtain rfl := freshAt_inj (hc0.symm.trans hc1)
  have hpre : trP.erase.prefix k ≤ trP.erase := Trace.prefix_le _ k
  have hr0' := Trace.EventLoggedAt.mono r0 _ _ _ hpre hr0
  obtain ⟨hjk, hj'⟩ := actionAt_prefix hj
  have hne : j ≠ t0 + 1 := by
    rintro rfl
    obtain ⟨ri', hri', hmem'⟩ := hj'
    obtain rfl := eventLoggedAt_unique hri' hr0'
    rw [hacts] at hmem'
    simp at hmem'
  exact ⟨D, t0 + 1, j, l, ⟨r0, hr0', by rw [hacts]; simp⟩, hj', by omega, hjk, (actionAt_prefix hl).2⟩

end Phoolproof_EA
