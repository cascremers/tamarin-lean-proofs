/-
  Design document §16 (D70, D81): the lemma `weak_data_agreement_D_claims_wrt_known_S` of
  `thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA.spthy`, proven
  with Bob DyLean's methodology, without hypotheses.

  The device `D` encrypts a fresh `rD` under the public key of its server `S` (`D_6`, logging
  `RunningD`), and both sides use the session key `k = f(<r(rS), r(rD)>)`. The server answers with
  `senc(f(r(rD)), k)` (`S_8`, logging `RunningS(S, D', <H, k>)`), and the device commits when it
  receives it (`D_10`). The labels, usages and predicates:
  * long-term keys are secret, with a usage that names their owner;
  * `rD` is secret, with a usage that names the server and the human of its run (`rdUsage S H`);
  * the encryption predicate under `X`'s public key: the message is `r(y)` for an `rD` of a run
    with the server `X`;
  * the encryption predicate of a session key `f(<r(x), r(y)>)` (D81: it sees the key, `encPredK`):
    the device's `<f(r(x)), idH, pw>` says that the human of `y`'s run has the user ID `idH`; the
    server's `f(r(y))` says that `RunningS(S, D', <H, k>)` was logged by a server whose human `H` has
    a user ID `idH`, and what that server learnt from the two parts it received: `y` is an `rD` of a
    run with `S` (or public), and the human of `y`'s run has the user ID `idH` (or `k` is public);
  * everything else on the network and the channels is publishable.
  When the device receives `senc(f(r(rD)), k)`, its `rD` is secret, so the server's predicate holds:
  the server is the device's (the usages of `rD` agree), and both humans have the user ID `idH`, so
  they are the same by the restriction `uniqueUserID`.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace MPAuth_EA

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- `B` acts as a human at `j`. -/
def humanAct (B : Bytes) (j : Nat) (trL : ExecTrace) : Prop :=
  ActionAt trL j (LAction.user (Action.H B)) ∨ ∃ x, ActionAt trL j (LAction.user (Action.H_role B x))

/-- The usage of `X`'s long-term key. -/
def ltkUsage (X : Bytes) : Usage := { type := "MPAuthLtk", tag := "", data := some X }

theorem ltkUsage_inj {X Y : Bytes} (h : ltkUsage X = ltkUsage Y) : X = Y := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The usage of a device's `rD`: the server and the human of its run. -/
def rdUsage (S H : Bytes) : Usage := { type := "MPAuthrD", tag := "", data := some (node "pair" [S, H]) }

theorem rdUsage_inj {S H S' H' : Bytes} (h : rdUsage S H = rdUsage S' H') : S = S' ∧ H = H' := by
  simp only [rdUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  simpa using (node_inj h).2

/-- `idH` is a user ID of `H`: `User(idH, H)` was logged. -/
def userOk (tr : ExecTrace) (idH H : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.User idH H))

theorem userOk_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {idH H : Bytes} (h : userOk tr1 idH H) :
    userOk tr2 idH H :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- The session key of `rS` and `rD`. -/
abbrev sessKey (x y : Bytes) : Bytes := node "f" [⟪node "r" [x], node "r" [y]⟫]

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- `y` is public. -/
def pubL (y : Bytes) (tr : ProofTrace) : Prop := y.WellFormed tr ∧ (y.label tr).CanFlow Label.pub tr.erase

/-- `y` is an `rD` of a run with the server `S`. -/
def rdOf (S y : Bytes) (tr : ProofTrace) : Prop := y.WellFormed tr ∧ ∃ H, y.HasUsage (rdUsage S H) tr

/-- The human of the run of the `rD` `y` has the user ID `idH`. -/
def devForm (y idH : Bytes) (tr : ProofTrace) : Prop :=
  y.WellFormed tr ∧ ∃ S H, y.HasUsage (rdUsage S H) tr ∧ userOk tr.erase idH H

/-- The server's answer under `k` for the `rD` `y`. -/
def srvForm (k y : Bytes) (tr : ProofTrace) : Prop :=
  ∃ S H idH D1, (∃ j, ActionAt tr.erase j (LAction.user (Action.RunningS S D1 ⟪H, k⟫))) ∧
    userOk tr.erase idH H ∧ (pubL y tr ∨ rdOf S y tr) ∧ (pubL k tr ∨ devForm y idH tr)

/-- The encryption predicate under `X`'s public key. -/
def ltkPred (u : Usage) (m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ X, u = ltkUsage X → ∃ y, m = node "r" [y] ∧ rdOf X y tr

/-- The encryption predicate of a session key. -/
def keyPred (k m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ x y, k = sessKey x y →
    (∀ a idH p, m = ⟪a, idH, p⟫ → devForm y idH tr) ∧ (m = node "f" [node "r" [y]] → srvForm k y tr)

end Forms

instance preds : AppPreds where
  encPred u m tr := ltkPred u m tr
  encPredK k u m tr := (isFresh k = true → ltkPred u m tr) ∧ keyPred k m tr
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    obtain ⟨y, rfl, hw, H, hu⟩ := h X hX
    exact ⟨y, rfl, Bytes.WellFormed.mono _ _ _ hle hw, H, Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := by
    refine .inr ?_
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    have he := Trace.erase.mono tr1 tr2 hle
    have hpubL : ∀ b, pubL b tr1 → pubL b tr2 := fun b ⟨hw, hf⟩ =>
      ⟨Bytes.WellFormed.mono _ _ _ hle hw,
        by rw [← Bytes.label.mono b tr1 tr2 hle hw]; exact Label.CanFlow.mono _ _ _ _ he hf⟩
    have hdev : ∀ y idH, devForm y idH tr1 → devForm y idH tr2 := fun y idH ⟨hw, S, H, hu, hU⟩ =>
      ⟨Bytes.WellFormed.mono _ _ _ hle hw, S, H, Bytes.HasUsage.mono _ _ _ _ hw hle hu, userOk_later he hU⟩
    have hrd : ∀ S y, rdOf S y tr1 → rdOf S y tr2 := fun S y ⟨hw, H, hu⟩ =>
      ⟨Bytes.WellFormed.mono _ _ _ hle hw, H, Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩
    refine ⟨fun hf X hX => ?_, fun x y hk => ?_⟩
    · obtain ⟨y, rfl, hy⟩ := h.1 hf X hX
      exact ⟨y, rfl, hrd X y hy⟩
    · obtain ⟨h1, h2⟩ := h.2 x y hk
      refine ⟨fun a idH p hm => hdev y idH (h1 a idH p hm), fun hm => ?_⟩
      obtain ⟨S, H, idH, D1, ⟨j, hj⟩, hU, hy, hkk⟩ := h2 hm
      exact ⟨S, H, idH, D1, ⟨j, actionAt_later he hj⟩, userOk_later he hU,
        hy.imp (hpubL y) (hrd S y), hkk.imp (hpubL k) (hdev y idH)⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A value on a secure channel (here always publishable). -/
def leakOn (_B x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr

theorem leakOn_later {B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (_hwf : x.WellFormed tr1)
    (h : leakOn B x tr1) : leakOn B x tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

theorem leakOn_pub {B x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : leakOn B x tr := h

/-- A value on a confidential channel (none in this protocol): publishable. -/
def confOk (_B x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr

/-- `X`'s long-term key: secret, with a usage that names `X`. -/
def keyOk (X k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (ltkUsage X) tr

theorem keyOk_later {X k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk X k tr1) : keyOk X k tr2 :=
  lift3 hle h

/-- A device's `rD`: secret, with a usage that names the server and the human of its run. -/
def rdOk (S H y : Bytes) (tr : ProofTrace) : Prop :=
  y.Invariant tr ∧ y.label tr = Label.secret ∧ y.HasUsage (rdUsage S H) tr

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
    | .ID_S _ _ => True
    | .AgSt_D0 _ _ t => ∀ H idH pkS, t = ⟪H, idH, pkS⟫ → userOk tr.erase idH H
    | .AgSt_D5 _ _ t => ∀ H idH pkS idS S rS, t = ⟪H, idH, pkS, idS, S, rS⟫ →
        userOk tr.erase idH H ∧ rS.Publishable tr ∧ ∀ skS, pkS = node "pk" [skS] → keyOk S skS tr
    | .AgSt_D7 _ _ t => ∀ H idH pkS idS S rS rD p, t = ⟪H, idH, pkS, idS, S, rS, rD, p⟫ →
        ∀ y, rD = node "r" [y] → rdOk S H y tr
    | .AgSt_S0 S _ t => ∀ skS H idS p idH, t = ⟪skS, H, idS, p, idH⟫ → keyOk S skS tr ∧ userOk tr.erase idH H
    | .AgSt_S3 S _ t => ∀ skS H idS p idH rS, t = ⟪skS, H, idS, p, idH, rS⟫ →
        keyOk S skS tr ∧ userOk tr.erase idH H
    | .AgSt_H0 _ _ t => ∀ D P S p idH idS, t = ⟪D, P, S, p, idH, idS⟫ → p.Publishable tr
    | .AgSt_H1 _ _ t => ∀ D P S p idH idS, t = ⟪D, P, S, p, idH, idS⟫ → p.Publishable tr
    | .AgSt_H6 _ _ t => ∀ D P S p idH idS, t = ⟪D, P, S, p, idH, idS⟫ → p.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    have hP : ∀ x : Bytes, x.Publishable tr1 → x.Publishable tr2 := fun x hx => Bytes.Publishable.mono_fast x tr1 tr2 hle hx
    have hIP : ∀ x : Bytes, x.Invariant tr1 ∧ x.Publishable tr1 → x.Invariant tr2 ∧ x.Publishable tr2 := fun x hx =>
      ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle hx.1, hP x hx.2⟩
    cases f with
    | HK _ _ x => exact hP x h
    | Out_S _ B _ x => exact hIP x h
    | Sec _ B _ x => exact hIP x h
    | In_S _ B _ x => exact hIP x h
    | Out_C _ B _ x => exact hIP x h
    | Conf B _ x => exact hIP x h
    | In_C _ B _ x => exact hIP x h
    | Out_A _ _ xn x => exact ⟨hP xn h.1, hP x h.2⟩
    | Auth _ xn x => exact ⟨hP xn h.1, hP x h.2⟩
    | In_A _ _ xn x => exact ⟨hP xn h.1, hP x h.2⟩
    | Password _ _ p => exact hP p h
    | Ltk X k => exact keyOk_later hle h
    | Pk _ p => exact hP p h
    | ID_S _ _ => trivial
    | AgSt_D0 _ _ t => exact fun H idH pkS ht => userOk_later he (h H idH pkS ht)
    | AgSt_D5 _ _ t =>
      intro H idH pkS idS S rS ht
      obtain ⟨h1, h2, h3⟩ := h H idH pkS idS S rS ht
      exact ⟨userOk_later he h1, hP rS h2, fun skS hs => keyOk_later hle (h3 skS hs)⟩
    | AgSt_D7 _ _ t =>
      intro H idH pkS idS S rS rD p ht y hy
      exact lift3 hle (h H idH pkS idS S rS rD p ht y hy)
    | AgSt_S0 S _ t =>
      intro skS H idS p idH ht
      obtain ⟨h1, h2⟩ := h skS H idS p idH ht
      exact ⟨keyOk_later hle h1, userOk_later he h2⟩
    | AgSt_S3 S _ t =>
      intro skS H idS p idH rS ht
      obtain ⟨h1, h2⟩ := h skS H idS p idH rS ht
      exact ⟨keyOk_later hle h1, userOk_later he h2⟩
    | AgSt_H0 _ _ t => exact fun D P S p idH idS ht => hP p (h D P S p idH idS ht)
    | AgSt_H1 _ _ t => exact fun D P S p idH idS ht => hP p (h D P S p idH idS ht)
    | AgSt_H6 _ _ t => exact fun D P S p idH idS ht => hP p (h D P S p idH idS ht)

/-- The device's commitment to `<H, k>`: a server `S` logged `RunningS(S, D', <H', k>)`, and `H'`
    and `H` have the same user ID. -/
def commitDOk (S H k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ idH H' D1, (∃ j, ActionAt tr.erase j (LAction.user (Action.RunningS S D1 ⟪H', k⟫))) ∧
    userOk tr.erase idH H' ∧ userOk tr.erase idH H

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .CommitD _ S p => ∀ H k, p = ⟪H, k⟫ → commitDOk S H k tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Messages and labels -/

theorem epw (xs : List Bytes) : app sig "pw" xs = node "pw" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem ef (xs : List Bytes) : app sig "f" xs = node "f" xs := app_free sig_known rfl (by decide)
theorem er (xs : List Bytes) : app sig "r" xs = node "r" xs := app_free sig_known rfl (by decide)
theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem es (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

theorem shape_f (args : List Bytes) : shape "f" args = .other := by
  rw [shape_of_not_reserved (by decide)]; rfl

theorem shape_r (args : List Bytes) : shape "r" args = .other := by
  rw [shape_of_not_reserved (by decide)]; rfl

/-- A generic node has the meet of its arguments' labels. -/
theorem label_other {f : String} {args : List Bytes} {tr : ProofTrace} (hf : f ∉ destructors)
    (hns : f ≠ "pk") (hs : shape f args = .other) :
    (node f args).label tr = args.foldr (fun a l => (a.label tr).meet l) Label.pub := by
  rw [node_label]; unfold labelRule; simp only [hf, hns, or_self, ↓reduceIte, hs]

theorem label_f (z : Bytes) (tr : ProofTrace) : (node "f" [z]).label tr = (z.label tr).meet Label.pub := by
  rw [label_other (by decide) (by decide) (shape_f _)]; rfl

theorem label_r (z : Bytes) (tr : ProofTrace) : (node "r" [z]).label tr = (z.label tr).meet Label.pub := by
  rw [label_other (by decide) (by decide) (shape_r _)]; rfl

theorem label_pair (a b : Bytes) (tr : ProofTrace) :
    (node "pair" [a, b]).label tr = (a.label tr).meet ((b.label tr).meet Label.pub) := by
  rw [label_other (by decide) (by decide) rfl]; rfl

theorem pair2 (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  rw [tuple_cons sig_known rfl]; rfl

/-- If a session key is corrupt, its `rD` is. -/
theorem corrupt_key {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((sessKey x y).label tr).IsCorrupt trL) : (y.label tr).IsCorrupt trL := by
  simp only [sessKey, label_f, pair2, label_pair, label_r, Label.isCorrupt_meet] at h
  exact h.1.2.1.1

/-- The answer `f(r(y))` flows to the session key. -/
theorem answer_canFlow (x y : Bytes) (tr : ProofTrace) :
    ((node "f" [node "r" [y]]).label tr).CanFlow ((sessKey x y).label tr) tr.erase := by
  intro trL _ hc
  have := corrupt_key hc
  simp only [label_f, label_r, Label.isCorrupt_meet]
  exact ⟨⟨this, trivial⟩, trivial⟩

/-- A public session key has a public `rD`. -/
theorem key_pub {x y : Bytes} {tr : ProofTrace} (h : ((sessKey x y).label tr).CanFlow Label.pub tr.erase) :
    (y.label tr).CanFlow Label.pub tr.erase :=
  fun trL hle _ => corrupt_key (h trL hle trivial)

/-- A secret value's usage is the one it was given. -/
theorem usage_eq {y : Bytes} {u : Usage} {tr : ProofTrace} (hl : y.label tr = Label.secret)
    (h : y.HasUsage u tr) : y.usage tr = u := by
  rcases h with h | h
  · exact h
  · rw [hl] at h; exact (secret_not_pub h).elim

theorem not_pubL {y : Bytes} {tr : ProofTrace} (hl : y.label tr = Label.secret) : ¬ pubL y tr := by
  rintro ⟨-, h⟩; rw [hl] at h; exact secret_not_pub h

theorem isFresh_node {f : String} {args : List Bytes} (h : isFresh (node f args) = true) : False := by
  simp [isFresh, bytes_disjoint.rnd_node] at h

theorem sessKey_inj {x y x' y' : Bytes} (h : sessKey x y = sessKey x' y') : x = x' ∧ y = y' := by
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact ⟨by simpa using (node_inj this.1).2, by simpa using (node_inj this.2).2⟩

theorem sessKey_app (x y : Bytes) : f(⟪r(x), r(y)⟫) = sessKey x y := by
  simp only [ef, er]

/-! ## The rules keep the invariant -/

/-- A secret key's usage is the one it was given. -/
theorem secret_usage {X k : Bytes} {tr : ProofTrace} (h : keyOk X k tr) : k.usage tr = ltkUsage X :=
  usage_eq h.2.1 h.2.2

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
  obtain ⟨hH, hS, -, -, hD, hidH, hidS, hP⟩ := hwf
  have hpw := hprems (Prem.persistent (LFact.user (Fact.Password σ.H σ.S σ.pw))) (by simp [Setup])
  have hkS := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.skS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hpw hkS
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hU : userOk tr'.erase σ.idH σ.H := ⟨_, actionAt_of_loggedAt hlog (by simp [Setup])⟩
  have hkS' := keyOk_later hle hkS
  have hpp : (node "pw" [σ.pw]).Publishable tr' :=
    node_publishable (by simpa using Bytes.Publishable.mono_fast _ tr tr' hle hpw)
  refine ⟨?_, by simp [Setup]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro H idH pkS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -⟩ := this
    exact hU
  · intro skS H idS p idH ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -, -, rfl⟩ := this
    exact ⟨hkS', hU⟩
  · trivial
  · exact isPub_publishable hD tr'
  · exact isPub_publishable hP tr'
  · exact isPub_publishable hS tr'
  · rw [epw]; exact hpp
  · exact isPub_publishable hidH tr'
  · exact isPub_publishable hidS tr'
  · intro D P S p idH idS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, -⟩ := this
    rw [epw]; exact hpp⟩

theorem d4_ok : RuleInvF D_4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨-, -, -, -, hidS, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D (pub "D_0") ⟪σ.H, σ.idH, pk(σ.skS)⟫)))
    (by simp [D_4])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.idS, r(σ.rS)⟫)) (by simp [D_4])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.skS))) (by simp [D_4])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  have hU := h1 _ _ _ rfl
  have hr := tuple_args_publishable sig_known rfl h2 (by simp) r(σ.rS) (by simp)
  refine ⟨by simp [eventInv_mkInstance, D_4, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have he := Trace.erase.mono tr tr' hle
  refine ⟨?_, by simp [D_4]⟩
  intro c hc
  simp only [D_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · intro H idH pkS idS S rS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, -, rfl, rfl⟩ := this
    refine ⟨userOk_later he hU, Bytes.Publishable.mono_fast _ tr tr' hle hr, fun skS hsk => ?_⟩
    rw [epk] at hsk
    obtain rfl : σ.skS = skS := by simpa using (node_inj hsk).2
    exact keyOk_later hle h3
  · have hp := isPub_publishable hidS tr'
    exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem d6_ok : RuleInvF D_6 (fun σ _ => (fun _ => Label.secret, rdUsage σ.S σ.H)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  obtain ⟨-, -, hidH, hskf, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D5 σ.D (pub "D_5")
    ⟪σ.H, σ.idH, pk(σ.skS), σ.idS, σ.S, r(σ.rS)⟫))) (by simp [D_6])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D ⟪pub "pw", pub "idH"⟫ ⟪pw(σ.pw), σ.idH⟫)))
    (by simp [D_6])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hU, hrS, hkS⟩ := h1 _ _ _ _ _ _ rfl
  have hkS := hkS σ.skS (epk _)
  have hpw := tuple_args_publishable sig_known rfl h2.2 (by simp) pw(σ.pw) (by simp)
  refine ⟨by simp [eventInv_mkInstance, D_6, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have he := Trace.erase.mono tr tr' hle
  have hrD : rdOk σ.S σ.H (D_6.rD fr) tr' := lift3 hle (hfr 0 (by decide))
  have hkS' := keyOk_later hle hkS
  have hrDi : (node "r" [D_6.rD fr]).Invariant tr' :=
    node_Invariant_other (shape_r _) (by simpa using hrD.1)
  have hrSp : r(σ.rS).Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' hle hrS
  rw [er] at hrSp
  have hrSi := hrSp.1
  have hrS0 : σ.rS.Publishable tr' := by
    simpa using node_args_publishable (by decide) (shape_r _) (by decide) hrSp
  have hki : (sessKey σ.rS (D_6.rD fr)).Invariant tr' := by
    refine node_Invariant_other (shape_f _) ?_
    simp only [List.mem_singleton, forall_eq, pair2]
    exact node_Invariant_other rfl (by simp [hrSi, hrDi])
  have hm : (⟪node "f" [node "r" [σ.rS]], σ.idH, node "pw" [σ.pw]⟫).Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨node_publishable (by simpa using hrSp), isPub_publishable hidH tr', ?_⟩
    rw [← epw]; exact Bytes.Publishable.mono_fast _ tr tr' hle hpw
  have hdev : devForm (D_6.rD fr) σ.idH tr' :=
    ⟨Bytes.wellFormed_of_invariant _ _ hrD.1, σ.S, σ.H, hrD.2.2, userOk_later he hU⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [D_6, List.mem_singleton] at hc
    subst hc
    intro H idH pkS idS S rS rD p ht y hy
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, -, -, -, rfl, -, rfl, -⟩ := this
    rw [er] at hy
    obtain rfl : D_6.rD fr = y := by simpa using (node_inj hy).2
    exact hrD
  · intro o ho
    simp only [D_6, List.mem_singleton] at ho
    subst ho
    simp only [ea, epk, es, er, ef, epw]
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨aenc_publishable hrDi hkS'.1 (Bytes.wellFormed_of_invariant _ _ hkS'.1) (.inl ⟨?_, ?_, ?_⟩),
      senc_publishable hm.1 hki (.inl ⟨publishable_canFlow hm _, fun hf => (isFresh_node hf).elim, ?_⟩)⟩
    · rw [hkS'.2.1]; intro trL _ hc; exact hc.elim
    · intro _ X hX
      rw [secret_usage hkS'] at hX
      obtain rfl := ltkUsage_inj hX
      exact ⟨D_6.rD fr, rfl, hdev.1, σ.H, hrD.2.2⟩
    · intro x y hxy
      have hxy' : σ.skS = sessKey x y := hxy
      rw [hxy'] at hskf
      exact (isFresh_node hskf).elim
    · intro x y hxy
      obtain ⟨rfl, rfl⟩ := sessKey_inj hxy
      refine ⟨fun a idH p hmm => ?_, fun hmm => ?_⟩
      · have := tuple_inj sig_known rfl (by simp) hmm
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨-, rfl, -⟩ := this
        exact hdev
      · rw [tuple_cons sig_known rfl] at hmm
        exact absurd (node_inj hmm).1 (by decide)⟩

theorem d10_ok : RuleInvF D_10 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D7 σ.D (pub "D_7")
    ⟪σ.H, σ.idH, pk(σ.skS), σ.idS, σ.S, r(σ.rS), r(σ.rD), pw(σ.pw)⟫))) (by simp [D_10])
  have h2 := hprems (Prem.linear (LFact.In senc(f(r(σ.rD)), f(⟪r(σ.rS), r(σ.rD)⟫)))) (by simp [D_10])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  have hrD : rdOk σ.S σ.H σ.rD tr := h1 _ _ _ _ _ _ _ _ rfl σ.rD (er _)
  simp only [es, ef, er] at h2
  have hcommit : commitDOk σ.S σ.H (sessKey σ.rS σ.rD) tr := by
    obtain ⟨-, hok | ⟨-, hkp⟩⟩ := senc_inv h2
    · obtain ⟨-, -, hk⟩ := hok
      obtain ⟨S1, H1, idH, D1, hrun, hU1, hy, hkk⟩ := (hk σ.rS σ.rD rfl).2 rfl
      have hu := usage_eq hrD.2.1 hrD.2.2
      rcases hy with hy | ⟨-, H2, hu2⟩
      · exact (not_pubL hrD.2.1 hy).elim
      rcases hkk with hkk | ⟨-, S0, H0, hu0, hU0⟩
      · exact (not_pubL hrD.2.1 ⟨Bytes.wellFormed_of_invariant _ _ hrD.1, key_pub hkk.2⟩).elim
      obtain ⟨rfl, -⟩ := rdUsage_inj (hu.symm.trans (usage_eq hrD.2.1 hu2))
      obtain ⟨-, rfl⟩ := rdUsage_inj (hu.symm.trans (usage_eq hrD.2.1 hu0))
      exact ⟨idH, H1, D1, hrun, hU1, hU0⟩
    · exact (not_pubL hrD.2.1 ⟨Bytes.wellFormed_of_invariant _ _ hrD.1, key_pub hkp.2⟩).elim
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [D_10, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · intro H k hp
      have := tuple_inj sig_known rfl (by simp) hp
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [sessKey_app]; exact hcommit
    · trivial
  · intro tr' hle _ _
    refine ⟨?_, by simp [D_10]⟩
    intro c hc
    simp only [D_10, List.mem_singleton] at hc
    subst hc
    have hp := pub_publishable "success" tr'
    exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem s2_ok : RuleInvF S_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  obtain ⟨-, -, -, hidS, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S (pub "S_0")
    ⟪σ.skS, σ.H, σ.idS, pw(σ.pw), σ.idH⟫))) (by simp [S_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hkS, hU⟩ := h1 _ _ _ _ _ rfl
  refine ⟨by simp [eventInv_mkInstance, S_2, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have he := Trace.erase.mono tr tr' hle
  have hrp := fresh_pub hle hfr 0 (by decide)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_2, List.mem_singleton] at hc
    subst hc
    intro skS H idS p idH rS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, -, -, rfl, -⟩ := this
    exact ⟨keyOk_later hle hkS, userOk_later he hU⟩
  · intro o ho
    simp only [S_2, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨isPub_publishable hidS tr', ?_⟩
    rw [er]; exact node_publishable (by simp only [List.mem_singleton, forall_eq]; exact hrp)⟩

theorem s8_ok : RuleInvF S_8 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨-, hskf, -, -, -, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S3 σ.S (pub "S_3")
    ⟪σ.skS, σ.H, σ.idS, pw(σ.pw), σ.idH, r(σ.rS)⟫))) (by simp [S_8])
  have h2 := hprems (Prem.linear (LFact.In ⟪aenc(r(σ.rD), pk(σ.skS)),
    senc(⟪f(r(σ.rS)), σ.idH, pw(σ.pw)⟫, f(⟪r(σ.rS), r(σ.rD)⟫))⟫)) (by simp [S_8])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  obtain ⟨hkS, hU⟩ := h1 _ _ _ _ _ _ rfl
  simp only [ea, epk, es, er, ef, epw] at h2
  have hargs := tuple_args_publishable sig_known rfl h2 (by simp)
  have ha := hargs (node "aenc" [node "r" [σ.rD], node "pk" [σ.skS]]) (by simp)
  have hsn := hargs (node "senc" [⟪node "f" [node "r" [σ.rS]], σ.idH, node "pw" [σ.pw]⟫, sessKey σ.rS σ.rD])
    (by simp)
  obtain ⟨hrDi, hae⟩ := aenc_inv ha
  have hrD0 : σ.rD.Invariant tr := by
    have := ((node_Invariant _ _ _).1 hrDi).1 σ.rD (by simp); exact this
  have hrDwf := Bytes.wellFormed_of_invariant _ _ hrD0
  have hy : pubL σ.rD tr ∨ rdOf σ.S σ.rD tr := by
    rcases hae with ⟨-, hp, -⟩ | hp
    · obtain ⟨y, hy, hrd⟩ := hp hskf σ.S (secret_usage hkS)
      obtain rfl : σ.rD = y := by simpa using (node_inj hy).2
      exact .inr hrd
    · have := node_args_publishable (by decide) (shape_r _) (by decide) hp σ.rD (by simp)
      exact .inl ⟨hrDwf, this.2⟩
  have hki : (sessKey σ.rS σ.rD).Invariant tr := ((node_Invariant _ _ _).1 hsn.1).1 _ (by simp)
  have hkk : pubL (sessKey σ.rS σ.rD) tr ∨ devForm σ.rD σ.idH tr := by
    obtain ⟨-, ⟨-, -, hkp⟩ | ⟨-, hkp⟩⟩ := senc_inv hsn
    · exact .inr ((hkp σ.rS σ.rD rfl).1 _ _ _ rfl)
    · exact .inl ⟨Bytes.wellFormed_of_invariant _ _ hkp.1, hkp.2⟩
  refine ⟨by simp [eventInv_mkInstance, S_8, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have he := Trace.erase.mono tr tr' hle
  have hrun : ActionAt tr'.erase tr.length
      (LAction.user (Action.RunningS σ.S σ.D ⟪σ.H, sessKey σ.rS σ.rD⟫)) := by
    rw [← sessKey_app]; exact actionAt_of_loggedAt hlog (by simp [S_8])
  have hpubL : ∀ b, pubL b tr → pubL b tr' := fun b ⟨hw, hf⟩ =>
    ⟨Bytes.WellFormed.mono _ _ _ hle hw,
      by rw [← Bytes.label.mono b tr tr' hle hw]; exact Label.CanFlow.mono _ _ _ _ he hf⟩
  have hsrv : srvForm (sessKey σ.rS σ.rD) σ.rD tr' := by
    refine ⟨σ.S, σ.H, σ.idH, σ.D, ⟨_, hrun⟩, userOk_later he hU, ?_, ?_⟩
    · rcases hy with h | ⟨hw, H, hu⟩
      · exact .inl (hpubL _ h)
      · exact .inr ⟨Bytes.WellFormed.mono _ _ _ hle hw, H, Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩
    · rcases hkk with h | ⟨hw, S, H, hu, hU'⟩
      · exact .inl (hpubL _ h)
      · exact .inr ⟨Bytes.WellFormed.mono _ _ _ hle hw, S, H, Bytes.HasUsage.mono _ _ _ _ hw hle hu,
          userOk_later he hU'⟩
  refine ⟨by simp [S_8], ?_⟩
  intro o ho
  simp only [S_8, List.mem_singleton] at ho
  subst ho
  simp only [es, er, ef]
  have hmi : (node "f" [node "r" [σ.rD]]).Invariant tr' :=
    node_Invariant_other (shape_f _) (by simpa using Bytes.Invariant.mono_fast _ tr tr' hle hrDi)
  refine senc_publishable hmi (Bytes.Invariant.mono_fast _ tr tr' hle hki)
    (.inl ⟨answer_canFlow _ _ _, fun hf => (isFresh_node hf).elim, fun x y hxy => ?_⟩)
  obtain ⟨rfl, rfl⟩ := sessKey_inj hxy
  refine ⟨fun a idH p hmm => ?_, fun _ => hsrv⟩
  rw [tuple_cons sig_known rfl] at hmm
  exact absurd (node_inj hmm).1 (by decide)⟩

theorem h1_ok : RuleInvF H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H (pub "H_0")
    ⟪σ.D, σ.P, σ.S, pw(σ.pw), σ.idH, σ.idS⟫))) (by simp [H_1])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := h0 _ _ _ _ _ _ rfl
  obtain ⟨-, -, -, hS, -, -, -⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hpw' := Bytes.Publishable.mono_fast _ tr tr' hle hpw
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [H_1, List.mem_singleton] at hc
    subst hc
    intro D P S p idH idS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, -⟩ := this
    exact hpw'
  · intro o ho
    simp only [H_1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, isPub_publishable hS tr'⟩⟩

theorem h5_ok : RuleInvF H_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H (pub "H_1")
    ⟪σ.D, σ.P, σ.S, pw(σ.pw), σ.idH, σ.idS⟫))) (by simp [H_5])
  simp only [Prem.fact, stateInv_user] at h0
  have hpw := h0 _ _ _ _ _ _ rfl
  obtain ⟨-, -, -, -, -, hidH, -⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, H_5, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hpw' := Bytes.Publishable.mono_fast _ tr tr' hle hpw
  refine ⟨?_, by simp [H_5]⟩
  intro c hc
  simp only [H_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · intro D P S p idH idS ht
    have := tuple_inj sig_known rfl (by simp) ht
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, -, rfl, -⟩ := this
    exact hpw'
  · have hp : ⟪pw(σ.pw), σ.idH⟫.Publishable tr' := tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hpw', isPub_publishable hidH tr'⟩)
    exact ⟨hp.1, leakOn_pub hp⟩⟩

theorem h11_ok : RuleInvF H_11 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_11, ActInv.inv], ?_⟩
  intro tr' _ _ _
  exact ⟨by simp [H_11], by simp [H_11]⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ⟨_, d6_ok⟩
  · exact ⟨_, d10_ok⟩
  · exact ⟨_, s2_ok⟩
  · exact ⟨_, s8_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, h5_ok⟩
  · exact ⟨_, h11_ok⟩

/-! ## The lemma -/

/-- **`weak_data_agreement_D_claims_wrt_known_S`**, proven with Bob DyLean's methodology: the
    server's answer under the session key names the device's server and a human with the same user
    ID as the device's, so the same human (`uniqueUserID`). -/
theorem weak_data_agreement_D_claims_wrt_known_S_proof : weak_data_agreement_D_claims_wrt_known_S := by
  intro tr h _ hres D S k i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change ∀ H k', ⟪pub "Human", k⟫ = ⟪H, k'⟫ → commitDOk S H k' (trP.prefix i) at hev
  obtain ⟨idH, H', D1, ⟨j, hj⟩, ⟨l1, hl1⟩, ⟨l2, hl2⟩⟩ := hev _ _ rfl
  rw [Trace.erase_prefix] at hj hl1 hl2
  obtain rfl := hres.2.2.2.2.2.1 idH H' (pub "Human") l1 l2 ⟨(actionAt_prefix hl1).2, (actionAt_prefix hl2).2⟩
  exact ⟨D1, j, (actionAt_prefix hj).2⟩

end MPAuth_EA
