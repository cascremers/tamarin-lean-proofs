/-
  Design document §16 (D70): the lemma `device_authentication` of
  `thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Soundproof_EA.spthy`,
  proven with Bob DyLean's methodology, without hypotheses.

  The server `S` sends `'record'` and then the record on a secure channel to the device `D` of its
  human; the device answers `'ok'` on a secure channel (`D_7`, logging `D(D)`); the server commits
  on receiving `'ok'` (`S_8`). All values are public here; the invariant is about who sends on the
  secure channels: a value on a secure channel from `A` to `B` was sent by a human `A`, by a
  started server `A`, or by a device `A` that acted after `B` started; or a restriction of the
  trace is violated (`bad`: two roles of one name, `notSameRole`, or a human action without set-up,
  `setup_for_IK`), which the restrictions exclude at the end. The device's server and the server's
  device are those of their set-up (`Roles`), so a server or device that acted as another role
  violates `notSameRole`.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Soundproof_EA

#tamarin_proof_traces

/-! ## Who sends on the secure channels -/

/-- `B` acts as a human at `j`. -/
def humanAct (B : Bytes) (j : Nat) (trL : ExecTrace) : Prop :=
  ActionAt trL j (LAction.user (Action.H B)) ∨ ∃ x, ActionAt trL j (LAction.user (Action.H_role B x))

theorem humanAct_later {B : Bytes} {j : Nat} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : humanAct B j tr1) :
    humanAct B j tr2 :=
  h.imp (actionAt_later hle) (fun ⟨x, hx⟩ => ⟨x, actionAt_later hle hx⟩)

/-- The conclusion of the restriction `notSameRole`. -/
def rolesOk (H1 H2 D1 D2 P1 P2 S1 S2 : Bytes) : Prop :=
  ¬H1 = D1 ∧ ¬H1 = D2 ∧ ¬H1 = P1 ∧ ¬H1 = P2 ∧ ¬H1 = S1 ∧ ¬H1 = S2 ∧ ¬D1 = P1 ∧ ¬D1 = P2 ∧ ¬D1 = S1 ∧
    ¬D1 = S2 ∧ ¬P1 = S1 ∧ ¬P1 = S2

/-- The trace violates `notSameRole` or `setup_for_IK`. -/
def bad (trL : ExecTrace) : Prop :=
  (∃ H1 H2 D1 D2 P1 P2 S1 S2 i j, ActionAt trL i (LAction.user (Action.Roles H1 D1 P1 S1)) ∧
    ActionAt trL j (LAction.user (Action.Roles H2 D2 P2 S2)) ∧ ¬rolesOk H1 H2 D1 D2 P1 P2 S1 S2) ∨
  (∃ H i, ActionAt trL i (LAction.user (Action.H H)) ∧ ∀ j, j < i → ¬ActionAt trL j (LAction.user (Action.Setup H)))

theorem bad_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : bad tr1) : bad tr2 := by
  rcases h with ⟨H1, H2, D1, D2, P1, P2, S1, S2, i, j, hi, hj, hn⟩ | ⟨H, i, hi, hno⟩
  · exact .inl ⟨H1, H2, D1, D2, P1, P2, S1, S2, i, j, actionAt_later hle hi, actionAt_later hle hj, hn⟩
  · refine .inr ⟨H, i, actionAt_later hle hi, fun j hj ⟨ri, hri, hm⟩ => hno j hj ⟨ri, ?_, hm⟩⟩
    obtain ⟨ri', hri', -⟩ := hi
    have hlt := Trace.lt_length_of_eventLoggedAt _ _ _ hri'
    exact Trace.eventLoggedAt_of_le_of_lt_length ri j tr1 tr2 (by omega) hle hri

/-- What a secure channel from `A` to `B` carries comes from a human `A`, a started server `A`,
    or a device `A` that acted after `B` started; or the trace is bad. -/
def chanOk (A B : Bytes) (trL : ExecTrace) : Prop :=
  (∃ j, humanAct A j trL) ∨ (∃ i, ActionAt trL i (LAction.user (Action.Sstart A))) ∨
    (∃ i j, ActionAt trL i (LAction.user (Action.Sstart B)) ∧ ActionAt trL j (LAction.user (Action.D A)) ∧ i < j) ∨
    bad trL

theorem chanOk_later {A B : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : chanOk A B tr1) : chanOk A B tr2 := by
  rcases h with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, j, hi, hj, hij⟩ | hb
  · exact .inl ⟨j, humanAct_later hle hj⟩
  · exact .inr (.inl ⟨i, actionAt_later hle hi⟩)
  · exact .inr (.inr (.inl ⟨i, j, actionAt_later hle hi, actionAt_later hle hj, hij⟩))
  · exact .inr (.inr (.inr (bad_later hle hb)))

/-- `Roles(H, D, P, S)` is logged for some `P`. -/
def rolesLogged (H D S : Bytes) (trL : ExecTrace) : Prop :=
  ∃ P l, ActionAt trL l (LAction.user (Action.Roles H D P S))

theorem rolesLogged_later {H D S : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : rolesLogged H D S tr1) :
    rolesLogged H D S tr2 := by
  obtain ⟨P, l, hl⟩ := h; exact ⟨P, l, actionAt_later hle hl⟩

/-- A server `S` that also has a human's role. -/
theorem bad_server_human {trL : ExecTrace} {H D S D' S' : Bytes} (h1 : rolesLogged H D S trL)
    (h2 : rolesLogged S D' S' trL) : bad trL := by
  obtain ⟨P, l, hl⟩ := h1; obtain ⟨P', l', hl'⟩ := h2
  exact .inl ⟨S, H, D', D, P', P, S', S, l', l, hl', hl, fun h => h.2.2.2.2.2.1 rfl⟩

/-- A server `S` that also has a device's role. -/
theorem bad_server_device {trL : ExecTrace} {H D S H' S' : Bytes} (h1 : rolesLogged H D S trL)
    (h2 : rolesLogged H' S S' trL) : bad trL := by
  obtain ⟨P, l, hl⟩ := h1; obtain ⟨P', l', hl'⟩ := h2
  exact .inl ⟨H', H, S, D, P', P, S', S, l', l, hl', hl, fun h => h.2.2.2.2.2.2.2.2.2.1 rfl⟩

/-- A device `D` that also has a human's role. -/
theorem bad_device_human {trL : ExecTrace} {H D S D' S' : Bytes} (h1 : rolesLogged H D S trL)
    (h2 : rolesLogged D D' S' trL) : bad trL := by
  obtain ⟨P, l, hl⟩ := h1; obtain ⟨P', l', hl'⟩ := h2
  exact .inl ⟨D, H, D', D, P', P, S', S, l', l, hl', hl, fun h => h.2.1 rfl⟩

/-- A device `D` that also has a server's role. -/
theorem bad_device_server {trL : ExecTrace} {H D S H' D' : Bytes} (h1 : rolesLogged H D S trL)
    (h2 : rolesLogged H' D' D trL) : bad trL := by
  obtain ⟨P, l, hl⟩ := h1; obtain ⟨P', l', hl'⟩ := h2
  exact .inl ⟨H, H', D, D', P, P', S, D, l, l', hl, hl', fun h => h.2.2.2.2.2.2.2.2.2.1 rfl⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A value on a confidential channel (none in this protocol): publishable. -/
def confOk (_B x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr

theorem confOk_later {B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (_hi : x.Invariant tr1)
    (h : confOk B x tr1) : confOk B x tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

/-- `Device(H, D)` is logged. -/
def deviceLogged (H D : Bytes) (trL : ExecTrace) : Prop :=
  ∃ l, ActionAt trL l (LAction.user (Action.Device H D))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .HK _ _ x => x.Publishable tr
    | .Out_S A B _ x => x.Invariant tr ∧ x.Publishable tr ∧ chanOk A B tr.erase
    | .Sec A B _ x => x.Invariant tr ∧ x.Publishable tr ∧ chanOk A B tr.erase
    | .In_S A B _ x => x.Invariant tr ∧ x.Publishable tr ∧ chanOk A B tr.erase
    | .Out_C _ B _ x => x.Invariant tr ∧ confOk B x tr
    | .Conf B _ x => x.Invariant tr ∧ confOk B x tr
    | .In_C _ B _ x => x.Invariant tr ∧ confOk B x tr
    | .Out_A _ _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .Auth _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .In_A _ _ xn x => xn.Publishable tr ∧ x.Publishable tr
    | .Password _ _ p => p.Publishable tr
    | .Ltk _ k => k.Publishable tr
    | .Pk _ p => p.Publishable tr
    | .AgSt_D0 D _ t => t.Publishable tr ∧ ∀ H S k, t = ⟪H, S, k⟫ → rolesLogged H D S tr.erase
    | .AgSt_D4 D _ t => t.Publishable tr ∧ ∀ H S k, t = ⟪H, S, k⟫ → rolesLogged H D S tr.erase
    | .AgSt_D5 D _ t => t.Publishable tr ∧ ∀ H S k r, t = ⟪H, S, k, r⟫ → rolesLogged H D S tr.erase
    | .AgSt_S0 S _ t => t.Publishable tr ∧ ∀ H D pk pw idH, t = ⟪H, D, pk, pw, idH⟫ →
        rolesLogged H D S tr.erase ∧ deviceLogged H D tr.erase
    | .AgSt_S4 S _ t => t.Publishable tr ∧ ∀ H D pk pw idH, t = ⟪H, D, pk, pw, idH⟫ →
        rolesLogged H D S tr.erase ∧ deviceLogged H D tr.erase ∧
        ∃ i, ActionAt tr.erase i (LAction.user (Action.Sstart S))
    | .AgSt_S7 S _ t => t.Publishable tr ∧ ∀ H D pk pw idH rec, t = ⟪H, D, pk, pw, idH, rec⟫ →
        rolesLogged H D S tr.erase ∧ deviceLogged H D tr.erase
    | .AgSt_H0 H _ t => t.Publishable tr ∧ ∀ P D S pw idH, t = ⟪P, D, S, pw, idH⟫ →
        rolesLogged H D S tr.erase
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    have P := fun x hx => Bytes.Publishable.mono_fast x tr1 tr2 hle hx
    have I := fun x hx => Bytes.Invariant.mono_fast x tr1 tr2 hle hx
    have dl : ∀ H D, deviceLogged H D tr1.erase → deviceLogged H D tr2.erase :=
      fun H D ⟨l, hl⟩ => ⟨l, actionAt_later he hl⟩
    cases f with
    | HK _ _ x => exact P _ h
    | Out_S A B _ x => exact ⟨I _ h.1, P _ h.2.1, chanOk_later he h.2.2⟩
    | Sec A B _ x => exact ⟨I _ h.1, P _ h.2.1, chanOk_later he h.2.2⟩
    | In_S A B _ x => exact ⟨I _ h.1, P _ h.2.1, chanOk_later he h.2.2⟩
    | Out_C _ B _ x => exact ⟨I _ h.1, P _ h.2⟩
    | Conf B _ x => exact ⟨I _ h.1, P _ h.2⟩
    | In_C _ B _ x => exact ⟨I _ h.1, P _ h.2⟩
    | Out_A _ _ xn x => exact ⟨P _ h.1, P _ h.2⟩
    | Auth _ xn x => exact ⟨P _ h.1, P _ h.2⟩
    | In_A _ _ xn x => exact ⟨P _ h.1, P _ h.2⟩
    | Password _ _ p => exact P _ h
    | Ltk _ k => exact P _ h
    | Pk _ p => exact P _ h
    | AgSt_D0 D _ t => exact ⟨P _ h.1, fun H S k ht => rolesLogged_later he (h.2 H S k ht)⟩
    | AgSt_D4 D _ t => exact ⟨P _ h.1, fun H S k ht => rolesLogged_later he (h.2 H S k ht)⟩
    | AgSt_D5 D _ t => exact ⟨P _ h.1, fun H S k r ht => rolesLogged_later he (h.2 H S k r ht)⟩
    | AgSt_S0 S _ t =>
      refine ⟨P _ h.1, fun H D pk pw idH ht => ?_⟩
      obtain ⟨h1, h2⟩ := h.2 H D pk pw idH ht
      exact ⟨rolesLogged_later he h1, dl _ _ h2⟩
    | AgSt_S4 S _ t =>
      refine ⟨P _ h.1, fun H D pk pw idH ht => ?_⟩
      obtain ⟨h1, h2, i, hi⟩ := h.2 H D pk pw idH ht
      exact ⟨rolesLogged_later he h1, dl _ _ h2, i, actionAt_later he hi⟩
    | AgSt_S7 S _ t =>
      refine ⟨P _ h.1, fun H D pk pw idH rec ht => ?_⟩
      obtain ⟨h1, h2⟩ := h.2 H D pk pw idH rec ht
      exact ⟨rolesLogged_later he h1, dl _ _ h2⟩
    | AgSt_H0 H _ t => exact ⟨P _ h.1, fun P' D S pw idH ht => rolesLogged_later he (h.2 P' D S pw idH ht)⟩

/-- `Setup(H)` comes with `Roles(H, D, P, S)`; a human role, a device's action and a server's start
    with the set-up of their agent; `CommitCA(S, H)` with the device of `H` that answered on the
    secure channel. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Setup H => ∃ D P S, LAction.user (Action.Roles H D P S) ∈ acts
    | .H_role H _ => ∃ D S, rolesLogged H D S tr.erase
    | .D X => ∃ H S, rolesLogged H X S tr.erase
    | .Sstart X => ∃ H D, rolesLogged H D X tr.erase
    | .CommitCA S H => ∃ D, deviceLogged H D tr.erase ∧ rolesLogged H D S tr.erase ∧ chanOk D S tr.erase
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## The roles behind the actions -/

/-- A human action at `j`: the human has a set-up, or the trace is bad. -/
theorem human_roles {trP : ProofTrace} (hinv : trP.Invariant) {X : Bytes} {j : Nat}
    (hh : humanAct X j trP.erase) : (∃ D S, rolesLogged X D S trP.erase) ∨ bad trP.erase := by
  rcases hh with hH | ⟨x, ri, hri, hm⟩
  · by_cases hs : ∃ j', j' < j ∧ ActionAt trP.erase j' (LAction.user (Action.Setup X))
    · obtain ⟨j', -, ri, hri, hm⟩ := hs
      have hev := Trace.eventInv_of_eventLoggedAt ri j' trP hinv hri _ hm
      obtain ⟨D, P, S, hr⟩ := hev
      exact .inl ⟨D, S, P, j', ri, hri, hr⟩
    · exact .inr (.inr ⟨X, j, hH, fun j' hj' hs' => hs ⟨j', hj', hs'⟩⟩)
  · have hev := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hm
    obtain ⟨D, S, P, l, hl⟩ := hev
    rw [Trace.erase_prefix] at hl
    exact .inl ⟨D, S, P, l, (actionAt_prefix hl).2⟩

/-- A device's action: the device has a set-up. -/
theorem device_roles {trP : ProofTrace} (hinv : trP.Invariant) {X : Bytes} {j : Nat}
    (hd : ActionAt trP.erase j (LAction.user (Action.D X))) : ∃ H S, rolesLogged H X S trP.erase := by
  obtain ⟨ri, hri, hm⟩ := hd
  obtain ⟨H, S, P, l, hl⟩ := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hm
  rw [Trace.erase_prefix] at hl
  exact ⟨H, S, P, l, (actionAt_prefix hl).2⟩

/-- A server's start: the server has a set-up. -/
theorem server_roles {trP : ProofTrace} (hinv : trP.Invariant) {X : Bytes} {j : Nat}
    (hd : ActionAt trP.erase j (LAction.user (Action.Sstart X))) : ∃ H D, rolesLogged H D X trP.erase := by
  obtain ⟨ri, hri, hm⟩ := hd
  obtain ⟨H, D, P, l, hl⟩ := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hm
  rw [Trace.erase_prefix] at hl
  exact ⟨H, D, P, l, (actionAt_prefix hl).2⟩

/-! ## The rules keep the invariant -/

theorem epw (xs : List Bytes) : app sig "pw" xs = node "pw" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem er (xs : List Bytes) : app sig "r" xs = node "r" xs := app_free sig_known rfl (by decide)

theorem fresh_pub {n : Nat} {fr : Vector Bytes n} {tr tr' : ProofTrace} (hle : tr ≤ tr')
    (hfr : ∀ i (hi : i < n), fr[i].Invariant tr ∧ fr[i].label tr = Label.pub ∧ fr[i].HasUsage Usage.nothing tr)
    (i : Nat) (hi : i < n) : fr[i].Publishable tr' := by
  have h := lift3 hle (hfr i hi)
  exact ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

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
  intro tr' hle _ hlog
  refine ⟨?_, by simp [H_send_S]⟩
  intro c hc
  simp only [H_send_S, List.mem_singleton] at hc
  subst hc
  have hp := Bytes.Publishable.mono_fast _ tr tr' hle hk
  exact ⟨hp.1, hp, .inl ⟨tr.length, .inl (actionAt_of_loggedAt hlog (by simp [H_send_S]))⟩⟩⟩

theorem h_receive_s_ok : RuleInvF H_receive_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H σ.«x.1» σ.«x.2»))) (by simp [H_receive_S])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_receive_S]⟩
  intro c hc
  simp only [H_receive_S, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ tr tr' hle hk.2.1⟩

theorem h_send_s2_ok : RuleInvF H_send_S2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S2])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S2])
  simp only [Prem.fact, stateInv_user] at hx hy
  refine ⟨by simp [eventInv_mkInstance, H_send_S2, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [H_send_S2]⟩
  intro c hc
  simp only [H_send_S2, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy⟩)
  exact ⟨hp.1, hp, .inl ⟨tr.length, .inl (actionAt_of_loggedAt hlog (by simp [H_send_S2]))⟩⟩⟩

theorem h_send_s3_ok : RuleInvF H_send_S3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S3])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S3])
  have hz := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«z.1» σ.«z.2»))) (by simp [H_send_S3])
  simp only [Prem.fact, stateInv_user] at hx hy hz
  refine ⟨by simp [eventInv_mkInstance, H_send_S3, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [H_send_S3]⟩
  intro c hc
  simp only [H_send_S3, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2», σ.«z.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy,
      Bytes.Publishable.mono_fast _ tr tr' hle hz⟩)
  exact ⟨hp.1, hp, .inl ⟨tr.length, .inl (actionAt_of_loggedAt hlog (by simp [H_send_S3]))⟩⟩⟩

theorem h_send_s4_ok : RuleInvF H_send_S4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hx := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«x.1» σ.«x.2»))) (by simp [H_send_S4])
  have hy := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«y.1» σ.«y.2»))) (by simp [H_send_S4])
  have hz := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«z.1» σ.«z.2»))) (by simp [H_send_S4])
  have hw := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.«w.1» σ.«w.2»))) (by simp [H_send_S4])
  simp only [Prem.fact, stateInv_user] at hx hy hz hw
  refine ⟨by simp [eventInv_mkInstance, H_send_S4, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [H_send_S4]⟩
  intro c hc
  simp only [H_send_S4, List.mem_singleton] at hc
  subst hc
  have hp : ⟪σ.«x.2», σ.«y.2», σ.«z.2», σ.«w.2»⟫.Publishable tr' := tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hx, Bytes.Publishable.mono_fast _ tr tr' hle hy,
      Bytes.Publishable.mono_fast _ tr tr' hle hz, Bytes.Publishable.mono_fast _ tr tr' hle hw⟩)
  exact ⟨hp.1, hp, .inl ⟨tr.length, .inl (actionAt_of_loggedAt hlog (by simp [H_send_S4]))⟩⟩⟩

theorem h_receive_s2_ok : RuleInvF H_receive_S2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H ⟪σ.«x.1», σ.«y.1»⟫
    ⟪σ.«x.2», σ.«y.2»⟫))) (by simp [H_receive_S2])
  simp only [Prem.fact, stateInv_user] at hk
  refine ⟨by simp [eventInv_mkInstance, H_receive_S2, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hp := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ tr tr' hle hk.2.1) (by simp)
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
  intro tr' hle _ _
  have hp := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ tr tr' hle hk.2.1) (by simp)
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

theorem pki_ok : RuleInvF publickeyinfrastructure (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hk := fresh_pub hle hfr 0 (by decide)
  have hpk : (node "pk" [fr[0]]).Publishable tr' := node_publishable (by simpa using hk)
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
  obtain ⟨hD, -, hH, hS, -, hidH, hP⟩ := hwf
  have hpw := hprems (Prem.persistent (LFact.user (Fact.Password σ.H σ.S σ.pw))) (by simp [Setup])
  have hk := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.D σ.skD))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hpw hk
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨σ.D, σ.P, σ.S, by simp [Setup]⟩
    all_goals trivial
  intro tr' hle _ hlog
  have hroles : rolesLogged σ.H σ.D σ.S tr'.erase := ⟨σ.P, tr.length, actionAt_of_loggedAt hlog (by simp [Setup])⟩
  have hdev : deviceLogged σ.H σ.D tr'.erase := ⟨tr.length, actionAt_of_loggedAt hlog (by simp [Setup])⟩
  have P := fun x hx => Bytes.Publishable.mono_fast x tr tr' hle hx
  have hDp := isPub_publishable hD tr'
  have hHp := isPub_publishable hH tr'
  have hSp := isPub_publishable hS tr'
  have hidp := isPub_publishable hidH tr'
  have hPp := isPub_publishable hP tr'
  have hkp := P _ hk
  have hpp : (node "pw" [σ.pw]).Publishable tr' := node_publishable (by simpa using P _ hpw)
  have hpkp : (node "pk" [σ.skD]).Publishable tr' := node_publishable (by simpa using hkp)
  refine ⟨?_, by simp [Setup]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hHp, hSp, hkp⟩), fun H S k ht => ?_⟩
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -⟩ := this
    exact hroles
  · rw [epk, epw]
    refine ⟨tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hHp, hDp, hpkp, hpp, hidp⟩), fun H D pk pw idH ht => ?_⟩
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -⟩ := this
    exact ⟨hroles, hdev⟩
  · exact hDp
  · exact hPp
  · exact hSp
  · rw [epw]; exact hpp
  · exact hHp
  · exact hidp
  · rw [epw]
    refine ⟨tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hPp, hDp, hSp, hpp, hidp⟩), fun P' D S pw idH ht => ?_⟩
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, rfl, rfl, -⟩ := this
    exact hroles⟩

theorem d4_ok : RuleInvF D_4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D (pub "D_0") ⟪σ.H, σ.S, σ.skD⟫))) (by simp [D_4])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨ht, hr⟩ := h1
  have hroles := hr _ _ _ rfl
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [D_4, List.mem_singleton] at ha
    subst ha
    exact ⟨σ.H, σ.S, hroles⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [D_4]⟩
  intro c hc
  simp only [D_4, List.mem_singleton] at hc
  subst hc
  refine ⟨Bytes.Publishable.mono_fast _ tr tr' hle ht, fun H S k ht' => ?_⟩
  have := tuple_inj sig_known rfl (by simp) ht'
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl, -⟩ := this
  exact rolesLogged_later (Trace.erase.mono tr tr' hle) hroles⟩

theorem dp5_ok : RuleInvF D_P_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D4 σ.D (pub "D_4") ⟪σ.H, σ.S, σ.skD⟫))) (by simp [D_P_5])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨ht, hr⟩ := h1
  have hroles := hr _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, D_P_5], ?_⟩
  intro tr' hle _ _
  have hrp : (node "r" [fr[0]]).Publishable tr' := node_publishable (by simpa using fresh_pub hle hfr 0 (by decide))
  have hc := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ tr tr' hle ht) (by simp)
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [D_P_5, List.mem_singleton] at hc'
    subst hc'
    rw [er]
    refine ⟨tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hc σ.H (by simp), hc σ.S (by simp), hc σ.skD (by simp), hrp⟩), fun H S k r ht' => ?_⟩
    have := tuple_inj sig_known rfl (by simp) ht'
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -⟩ := this
    exact rolesLogged_later (Trace.erase.mono tr tr' hle) hroles
  · intro o ho
    simp only [D_P_5, List.mem_singleton] at ho
    subst ho
    rw [er]; exact hrp⟩

theorem d7_ok : RuleInvF D_7 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D5 σ.D (pub "D_5")
    ⟪σ.H, σ.S, σ.skD, r(σ.r)⟫))) (by simp [D_7])
  simp only [Prem.fact, stateInv_user] at h1
  have hroles := h1.2 _ _ _ _ rfl
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.S σ.D (pub "l")
    ⟪senc(⟪σ.S, r(σ.r)⟫, σ.k),
      aenc(σ.k, pk(σ.skD))⟫))) (by simp [D_7])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, -, hch⟩ := h2
  -- what the server's channel gives: a started server, or a bad trace
  have key : (∃ i, ActionAt tr.erase i (LAction.user (Action.Sstart σ.S))) ∨ bad tr.erase := by
    rcases hch with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, j, -, hj, -⟩ | hb
    · rcases human_roles hinv hj with ⟨D', S', hr⟩ | hb
      · exact .inr (bad_server_human hroles hr)
      · exact .inr hb
    · exact .inl ⟨i, hi⟩
    · obtain ⟨H', S', hr⟩ := device_roles hinv hj
      exact .inr (bad_server_device hroles hr)
    · exact .inr hb
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [D_7, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨σ.H, σ.S, hroles⟩
    · trivial
  intro tr' hle _ hlog
  have he := Trace.erase.mono tr tr' hle
  have hD : ActionAt tr'.erase tr.length (LAction.user (Action.D σ.D)) := actionAt_of_loggedAt hlog (by simp [D_7])
  refine ⟨?_, by simp [D_7]⟩
  intro c hc
  simp only [D_7, List.mem_singleton] at hc
  subst hc
  have hok := pub_publishable "ok" tr'
  refine ⟨hok.1, hok, ?_⟩
  rcases key with ⟨i, hi⟩ | hb
  · have hlt : i < tr.length := by
      obtain ⟨ri, hri, -⟩ := hi
      have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
      rwa [Trace.length_erase] at this
    exact .inr (.inr (.inl ⟨i, tr.length, actionAt_later he hi, hD, hlt⟩))
  · exact .inr (.inr (.inr (bad_later he hb)))⟩

theorem s2_ok : RuleInvF S_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S (pub "S_0")
    ⟪σ.H, σ.D, pk(σ.skD), pw(σ.pw), σ.idH⟫))) (by simp [S_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨ht, hr⟩ := h1
  obtain ⟨hroles, hdev⟩ := hr _ _ _ _ _ rfl
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_2, List.mem_singleton] at ha
    subst ha
    exact ⟨σ.H, σ.D, hroles⟩
  intro tr' hle _ hlog
  have he := Trace.erase.mono tr tr' hle
  have hst : ActionAt tr'.erase tr.length (LAction.user (Action.Sstart σ.S)) := actionAt_of_loggedAt hlog (by simp [S_2])
  have ht' := Bytes.Publishable.mono_fast _ tr tr' hle ht
  have hc := tuple_args_publishable sig_known rfl ht' (by simp)
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [S_2, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · refine ⟨ht', fun H D pk pw idH ht'' => ?_⟩
      have := tuple_inj sig_known rfl (by simp) ht''
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, -⟩ := this
      exact ⟨rolesLogged_later he hroles, by obtain ⟨l, hl⟩ := hdev; exact ⟨l, actionAt_later he hl⟩, _, hst⟩
    · have hrec := pub_publishable "record" tr'
      exact ⟨hrec.1, hrec, .inr (.inl ⟨_, hst⟩)⟩
  · intro o ho
    simp only [S_2, List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hc _ (by simp)⟩)⟩

theorem s6_ok : RuleInvF S_6 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S4 σ.S (pub "S_4")
    ⟪σ.H, σ.D, pk(σ.skD), pw(σ.pw), σ.idH⟫))) (by simp [S_6])
  have h2 := hprems (Prem.linear (LFact.In σ.record)) (by simp [S_6])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  obtain ⟨ht, hr⟩ := h1
  obtain ⟨hroles, hdev, i, hi⟩ := hr _ _ _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, S_6, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have he := Trace.erase.mono tr tr' hle
  have ht' := Bytes.Publishable.mono_fast _ tr tr' hle ht
  have hrec := Bytes.Publishable.mono_fast _ tr tr' hle h2
  have hc := tuple_args_publishable sig_known rfl ht' (by simp)
  refine ⟨?_, by simp [S_6]⟩
  intro c hc'
  simp only [S_6, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · refine ⟨tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hc σ.H (by simp), hc σ.D (by simp), hc _ (by simp), hc _ (by simp), hc σ.idH (by simp), hrec⟩),
      fun H D pk pw idH rec ht'' => ?_⟩
    have := tuple_inj sig_known rfl (by simp) ht''
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -⟩ := this
    exact ⟨rolesLogged_later he hroles, by obtain ⟨l, hl⟩ := hdev; exact ⟨l, actionAt_later he hl⟩⟩
  · exact ⟨hrec.1, hrec, .inr (.inl ⟨i, actionAt_later he hi⟩)⟩⟩

theorem s8_ok : RuleInvF S_8 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S7 σ.S (pub "S_7")
    ⟪σ.H, σ.D, pk(σ.skD), pw(σ.pw), σ.idH, σ.record⟫))) (by simp [S_8])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.S (pub "l") (pub "ok")))) (by simp [S_8])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hroles, hdev⟩ := h1.2 _ _ _ _ _ _ rfl
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [S_8], by simp [S_8]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [S_8, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact ⟨σ.D, hdev, hroles, h2.2.2⟩⟩

theorem h1_ok : RuleInvF H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H (pub "H_0")
    ⟪σ.P, σ.D, σ.S, pw(σ.pw), σ.idH⟫))) (by simp [H_1])
  simp only [Prem.fact, stateInv_user] at h0
  obtain ⟨ht, hr⟩ := h0
  have hroles := hr _ _ _ _ _ rfl
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨σ.D, σ.S, hroles⟩
    all_goals trivial
  intro tr' hle _ _
  have hc := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ tr tr' hle ht) (by simp)
  refine ⟨by simp [H_1], ?_⟩
  intro o ho
  simp only [H_1, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨tuple_pub (by simp) ?_, tuple_pub (by simp) ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_publishable _ _, pub_publishable _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hc σ.S (by simp), hc σ.idH (by simp), hc _ (by simp)⟩⟩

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
  · exact ⟨_, d4_ok⟩
  · exact ⟨_, d7_ok⟩
  · exact ⟨_, dp5_ok⟩
  · exact ⟨_, s2_ok⟩
  · exact ⟨_, s6_ok⟩
  · exact ⟨_, s8_ok⟩
  · exact ⟨_, h1_ok⟩

/-! ## The lemma -/

/-- A bad trace violates the restrictions. -/
theorem not_bad {trP : ProofTrace} (hres : Restrictions trP.erase) : ¬bad trP.erase := by
  rintro (⟨H1, H2, D1, D2, P1, P2, S1, S2, i, j, hi, hj, hn⟩ | ⟨H, i, hi, hno⟩)
  · exact hn (hres.2.2.1 H1 H2 D1 D2 P1 P2 S1 S2 i j ⟨hi, hj⟩)
  · obtain ⟨j, hj, hlt⟩ := hres.1 H i hi
    exact hno j hlt hj

/-- **`device_authentication`**, proven with Bob DyLean's methodology: the server received `'ok'`
    on the secure channel from its human's device, which sent it after the server started; a
    device or human acting in another role violates the restrictions. -/
theorem device_authentication_proof : device_authentication := by
  intro tr h _ hres S k hk
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hk
  have hev := Trace.eventInv_of_eventLoggedAt ri k trP hinv hri _ hmem
  change ∃ D, deviceLogged _ D _ ∧ rolesLogged _ D S _ ∧ chanOk D S _ at hev
  obtain ⟨D, ⟨l, hl⟩, hroles, hch⟩ := hev
  rw [Trace.erase_prefix] at hl hroles hch
  have hpre : trP.erase.prefix k ≤ trP.erase := Trace.prefix_le _ k
  have hroles' := rolesLogged_later hpre hroles
  have hnb := not_bad hres
  rcases hch with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, j, hi, hj, hij⟩ | hb
  · rcases human_roles hinv (humanAct_later hpre hj) with ⟨D', S', hr⟩ | hb
    · exact (hnb (bad_device_human hroles' hr)).elim
    · exact (hnb hb).elim
  · obtain ⟨H', D', hr⟩ := server_roles hinv (actionAt_later hpre hi)
    exact (hnb (bad_device_server hroles' hr)).elim
  · obtain ⟨hjk, hj'⟩ := actionAt_prefix hj
    exact ⟨D, i, j, l, (actionAt_prefix hi).2, hj', hij, hjk, (actionAt_prefix hl).2⟩
  · exact (hnb (bad_later hpre hb)).elim

end Soundproof_EA
