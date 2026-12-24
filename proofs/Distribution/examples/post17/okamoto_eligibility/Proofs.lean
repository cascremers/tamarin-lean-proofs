/-
  Design document §14 item 37 (D200, D201): the lemmas `types` and `eligibility` of
  `examples/post17/okamoto_eligibility.spthy` (Okamoto's voting protocol, with blind signatures and
  trapdoor commitments as `[convergent]` equations), proven with Bob DyLean's methodology, without
  hypotheses.

  As in `ConvFOOEligibilityProofs`: `blind` gets the role `ibe` with symbols the theory does not use
  (`TamarinDyLean/ProtocolProofs/BlindSig.lean`), so `blind(m, b)` is public, reveals `m`, and its factor `b` may stay
  secret; the signature predicate sees the key's usage (a voter's key signs the blinded commitment
  `blind(tdcommit(v, r, td), b)` of a `V_1` step, with a secret `b`; the administrator's key signs a
  registered one, or its commitment). The trapdoor commitments `tdcommit`, `f` and `open` are generic
  symbols, and their equations keep publishability (D201); a voter's `~r` and `~td` are public. So
  `A_1` receives the blinded commitment of a `V_1` step (`types`), and a voter's `V_2` that accepts the
  administrator's signature of `blind(x, b)` saw `Registered(blind(x, b))` before; the tallier's `T_1`
  publishes that `x` (`eligibility`).
-/
import Distribution.examples.post17.okamoto_eligibility.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace Okamoto_Eligibilty

namespace Elig

#tamarin_proof_traces roles [("blind", .ibe "BlindP" "BlindM" "BlindQ")]

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

def voterU : Usage := { type := "OkamotoVoterLtk", tag := "", data := none }
def adminU : Usage := { type := "OkamotoAdminLtk", tag := "", data := none }

theorem voter_ne_admin : voterU ≠ adminU := by simp [voterU, adminU]

section Preds

variable [Bytes.WellFormed.Def] [Bytes.label.Def]

/-- The blinded commitment `m = blind(tdcommit(v, r, td), b)` of a `V_1` step, with a secret `b`. -/
def VoterOK (m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ v rr td b, m = node "blind" [node "tdcommit" [v, rr, td], b] ∧ b.WellFormed tr ∧ b.label tr = Label.secret ∧
    ∃ i, ActionAt tr.erase i (LAction.user (Action.Create_V_1 m))

/-- A registered blinded commitment `e` of a `V_1` step, or its commitment. -/
def AdminOK (m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ e, (∃ i, ActionAt tr.erase i (LAction.user (Action.Registered e))) ∧ VoterOK e tr ∧
    (m = e ∨ ∃ x b, e = node "blind" [x, b] ∧ m = x)

variable [Bytes.WellFormed.mono.Proof] [Bytes.label.mono.Proof]

theorem voterOK_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : VoterOK m tr1) : VoterOK m tr2 := by
  obtain ⟨v, rr, td, b, hm, hw, hl, i, h1⟩ := h
  have hE := Trace.erase.mono _ _ hle
  exact ⟨v, rr, td, b, hm, Bytes.WellFormed.mono _ _ _ hle hw, by rw [← Bytes.label.mono _ _ _ hle hw]; exact hl,
    i, actionAt_later hE h1⟩

theorem adminOK_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : AdminOK m tr1) : AdminOK m tr2 := by
  obtain ⟨e, ⟨i, hi⟩, hv, hm⟩ := h
  exact ⟨e, ⟨i, actionAt_later (Trace.erase.mono _ _ hle) hi⟩, voterOK_later hle hv, hm⟩

end Preds

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK _ u m tr := (u = voterU ∧ VoterOK m tr) ∨ (u = adminU ∧ AdminOK m tr)
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    rcases h with ⟨hu, h⟩ | ⟨hu, h⟩
    · exact .inl ⟨hu, voterOK_later hle h⟩
    · exact .inr ⟨hu, adminOK_later hle h⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A long-term key of usage `u`: secret. -/
def keyOf (u : Usage) (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage u tr

/-- `Registered(blind(x, b))` was logged, for some `b`. -/
def RegB (x : Bytes) (tr : ProofTrace) : Prop :=
  ∃ b i, ActionAt tr.erase i (LAction.user (Action.Registered (node "blind" [x, b])))

theorem regB_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : RegB x tr1) : RegB x tr2 :=
  let ⟨b, i, hi⟩ := h; ⟨b, i, actionAt_later (Trace.erase.mono _ _ hle) hi⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk _ k => keyOf voterU k tr
    | .Pk _ p => ∃ k, p = node "pk" [k] ∧ keyOf voterU k tr
    | .AdminLtk _ k => keyOf adminU k tr
    | .AdminPk _ p => ∃ k, p = node "pk" [k] ∧ keyOf adminU k tr
    | .St_V_1 _ _ r _ td => r.Publishable tr ∧ td.Publishable tr
    | .P_Ch_Timeliness _ _ x => RegB x tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk _ k => exact lift3 hle h
    | Pk _ p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, lift3 hle hk⟩
    | AdminLtk _ k => exact lift3 hle h
    | AdminPk _ p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, lift3 hle hk⟩
    | St_V_1 _ _ r _ td =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | P_Ch_Timeliness _ _ x => exact regB_later hle h

/-- `In_A_1(e)`: `e` is the blinded commitment of an earlier `V_1` step; `VotePublished(x)`: some
    `blind(x, b)` was registered before. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .In_A_1 e => ∃ j, ActionAt tr.erase j (LAction.user (Action.Create_V_1 e))
    | .VotePublished x => RegB x tr
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem with blind signatures -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- Without the blind-signature, unblinding and trapdoor-commitment equations, the theory's equations
    are known to the label theory. -/
theorem sig_known : KnownEqs (sig.keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

/-- A secret value is not publishable. -/
theorem secret_not_pub {b : Bytes} {tr : ProofTrace} (hl : b.label tr = Label.secret) (hp : b.Publishable tr) :
    False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hl] at hc
  exact hc

/-- The signature predicates are closed under unblinding by `blind`: a voter's factor is secret, and
    the administrator's signature of `blind(x, b)` unblinds to that of `x`. -/
theorem blind_drop (tr : ProofTrace) : BlindDropAt "blind" tr := by
  intro k u m r h hr
  rcases h with ⟨hu, v, rr, td, b, hm, -, hl, -⟩ | ⟨hu, e, hreg, hv, hm⟩
  · obtain ⟨-, hl'⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at hl'
    obtain ⟨-, rfl⟩ := hl'
    exact (secret_not_pub hl hr).elim
  · refine .inr ⟨hu, e, hreg, hv, .inr ?_⟩
    obtain ⟨v, rr, td, b, rfl, -⟩ := hv
    rcases hm with hm | ⟨x, b', he, hm⟩
    · obtain ⟨-, hl'⟩ := node_inj hm
      simp only [List.cons.injEq, and_true] at hl'
      exact ⟨_, b, rfl, hl'.1⟩
    · obtain ⟨-, hl'⟩ := node_inj he
      simp only [List.cons.injEq, and_true] at hl'
      rw [← hl'.1] at hm
      exact absurd (node_inj hm).1 (by decide)

theorem blindSyms_eq : sig.blindSyms = ["blind"] := by decide

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_extra sig_known (fun tr _ B hB => by
    rw [blindSyms_eq, List.mem_singleton] at hB; subst hB; exact blind_drop tr)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-! ## Terms -/

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsign (m k : Bytes) : sign_u(m, k) = node "sign_u" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hblind (m r : Bytes) : blind(m, r) = node "blind" [m, r] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- The second of three patterns is a node. -/
def secondIsApp : List Semantics.EquationTerm → Bool
  | [_, .app _ _, _] => true
  | _ => false

/-- Every equation with `tdcommit` at its root has a node as its second argument. -/
def tdShape (rr : Semantics.RRule) : Bool :=
  match rr.lhs with
  | .app g ps => g != "tdcommit" || secondIsApp ps
  | .var _ => true

theorem td_shape : (sig.rules.all tdShape) = true := by decide

/-- A trapdoor commitment with an atom as its random value is a node. -/
theorem htd (m r t : Bytes) (hr : r.view? AppF = none) : tdcommit(m, r, t) = node "tdcommit" [m, r, t] := by
  have hfs : sig.rules.findSome? (fun rr => rr.rewrite? "tdcommit" [m, r, t]) = none := by
    apply List.findSome?_eq_none_iff.2
    intro rr hrr
    have hc := List.all_eq_true.1 td_shape rr hrr
    cases hrw : rr.rewrite? "tdcommit" [m, r, t] with
    | none => rfl
    | some b =>
      exfalso
      rcases rr with ⟨lhs, rhs⟩
      cases lhs using Semantics.EquationTerm.cases with
      | var n => simp [Semantics.RRule.rewrite?] at hrw
      | app g ps =>
        obtain ⟨hg, sb, hargs, -⟩ := rewrite_sound hrw
        subst hg
        simp only [tdShape, bne_self_eq_false, Bool.false_or] at hc
        have : ∃ p1 h qs p3, ps = [p1, .app h qs, p3] := by
          unfold secondIsApp at hc
          split at hc
          · exact ⟨_, _, _, _, rfl⟩
          · cases hc
        obtain ⟨p1, h, qs, p3, rfl⟩ := this
        simp only [instEquationTerms, instEquationTerm, List.cons.injEq] at hargs
        rw [hargs.2.1, node_view] at hr
        cases hr
  unfold Tamarin.app
  rw [hfs]
  rfl

/-- The attacker's applications keep publishability, on every trace. -/
theorem app_pub {tr : ProofTrace} (f : String) (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false) : (Tamarin.app sig f args).Publishable tr :=
  app_publishable_extra sig_known (fun B hB => by
    rw [blindSyms_eq, List.mem_singleton] at hB; subst hB; exact blind_drop _) f args h hpriv (.inl rfl) (.inl rfl)

theorem sign_role : AppRoles.role "sign_u" = some .recSig := by decide
theorem blind_role : AppRoles.role "blind" = some (.ibe "BlindP" "BlindM" "BlindQ") := by decide

theorem pub_pub {b : Bytes} {tr : ProofTrace} (hi : b.Invariant tr) (hl : b.label tr = Label.pub) :
    b.Publishable tr := ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

/-- A key of usage `u`: its usage is `u` (it is secret). -/
theorem key_usage {u : Usage} {k : Bytes} {tr : ProofTrace} (hk : keyOf u k tr) : k.usage tr = u := by
  rcases hk.2.2 with h | h
  · exact h
  · have hc := corrupt_of_canFlow h
    rw [hk.2.1] at hc
    exact hc.elim

/-- A publishable signature under a key of usage `u` satisfies the signature predicate of `u`. -/
theorem sign_pred {u : Usage} {m k : Bytes} {tr : ProofTrace} (hk : keyOf u k tr)
    (h : (node "sign_u" [m, k]).Publishable tr) :
    (u = voterU ∧ VoterOK m tr) ∨ (u = adminU ∧ AdminOK m tr) := by
  have hi := h.1
  rw [node_Invariant, shape_role sign_role (by decide)] at hi
  simp only [roleShape, invExtra] at hi
  rcases hi.2 with hp | hp
  · have hp' : AppPreds.signPredK k (k.usage tr) m tr := hp
    rw [key_usage hk] at hp'
    exact hp'
  · exact (secret_not_pub hk.2.1 hp).elim

theorem voter_sign {m k : Bytes} {tr : ProofTrace} (hk : keyOf voterU k tr)
    (h : (node "sign_u" [m, k]).Publishable tr) : VoterOK m tr := by
  rcases sign_pred hk h with ⟨-, h⟩ | ⟨he, -⟩
  · exact h
  · exact (voter_ne_admin he).elim

theorem admin_sign {m k : Bytes} {tr : ProofTrace} (hk : keyOf adminU k tr)
    (h : (node "sign_u" [m, k]).Publishable tr) : AdminOK m tr := by
  rcases sign_pred hk h with ⟨he, -⟩ | ⟨-, h⟩
  · exact (voter_ne_admin he.symm).elim
  · exact h

/-- A signature of a publishable message under a key of usage `u` whose predicate holds. -/
theorem sign_pub {u : Usage} {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : keyOf u k tr)
    (hp : (u = voterU ∧ VoterOK m tr) ∨ (u = adminU ∧ AdminOK m tr)) : (node "sign_u" [m, k]).Publishable tr := by
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hm.1
    · exact hk.1
  · rw [shape_role sign_role (by decide)]
    simp only [roleShape, invExtra]
    left
    show AppPreds.signPredK k (k.usage tr) m tr
    rw [key_usage hk]
    exact hp
  · rw [node_label, labelRule_recSig sign_role (by decide)]; exact hm.2

/-- A blinding of a publishable message by an atom is publishable (its factor may be secret). -/
theorem blind_pub {m b : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hb : b.Invariant tr)
    (hv : b.view? AppF = none) : (node "blind" [m, b]).Publishable tr := by
  have hsh : shape "blind" [m, b] = .ienc m b "BlindP" "BlindM" "BlindQ" := by
    rw [shape_role blind_role (by decide)]; rfl
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hm.1
    · exact hb
  · rw [hsh]
    simp only [invExtra, ibeKey?, hv]
    exact hm
  · rw [node_label]
    have : labelRule tr "blind" [m, b] (·.label tr) = Label.pub := by
      unfold labelRule
      rw [hsh]
      simp [destructors]
    rw [this]
    exact Label.canFlow_refl _ _

theorem pair_pub {a b : Bytes} {tr : ProofTrace} (h : (node "pair" [a, b]).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨node_args_publishable (by decide) (by unfold shape; simp [reserved]) (by decide) h a (by simp),
    node_args_publishable (by decide) (by unfold shape; simp [reserved]) (by decide) h b (by simp)⟩

theorem pair_mk {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (node "pair" [a, b]).Publishable tr := by
  refine node_publishable ?_ (.inl (by decide))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-! ## The rules keep the invariant -/

theorem regV_ok : RuleInvF Register_Voter_pk (fun _ _ => (fun _ => Label.secret, voterU)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Register_Voter_pk, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_Voter_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨_, hpk _, h0⟩
  · intro o ho
    simp only [Register_Voter_pk, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

theorem regA_ok : RuleInvF Register_Admin_pk (fun _ _ => (fun _ => Label.secret, adminU)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Register_Admin_pk, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_Admin_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨_, hpk _, h0⟩
  · intro o ho
    simp only [Register_Admin_pk, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

/-- `V_1`'s random `~r` and trapdoor `~td` are public, its blinding factor `~b` secret. -/
def v1Labels : Nat → (Bytes → Label) × Usage
  | 1 => (fun _ => Label.secret, Usage.nothing)
  | _ => (fun _ => Label.pub, Usage.nothing)

theorem v1_ok : RuleInvF V_1 (fun _ i => v1Labels i) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.V σ.ltkV))) (by simp [V_1])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf voterU σ.ltkV tr := hk
  refine ⟨by simp [eventInv_mkInstance, V_1, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have h2 := lift3 hle (hfr 2 (by decide))
  have h0' : (V_1.r fr).Invariant tr' ∧ (V_1.r fr).label tr' = Label.pub := ⟨h0.1, h0.2.1⟩
  have h1' : (V_1.b fr).Invariant tr' ∧ (V_1.b fr).label tr' = Label.secret := ⟨h1.1, h1.2.1⟩
  have h2' : (V_1.td fr).Invariant tr' ∧ (V_1.td fr).label tr' = Label.pub := ⟨h2.1, h2.2.1⟩
  have hrv : (V_1.r fr).view? AppF = none := view_none_of_fresh bytes_disjoint (hfresh 0 (by decide)).1
  have hbv : (V_1.b fr).view? AppF = none := view_none_of_fresh bytes_disjoint (hfresh 1 (by decide)).1
  have hxe : V_1.x σ fr = node "tdcommit" [σ.vote, V_1.r fr, V_1.td fr] := htd _ _ _ hrv
  have hee : V_1.e σ fr = node "blind" [V_1.x σ fr, V_1.b fr] := hblind _ _
  have hr : (V_1.r fr).Publishable tr' := pub_pub h0'.1 h0'.2
  have htdp : (V_1.td fr).Publishable tr' := pub_pub h2'.1 h2'.2
  have hvote : σ.vote.Publishable tr' := isPub_publishable hwf.2.2 tr'
  have hk' : keyOf voterU σ.ltkV tr' := lift3 hle hk
  have hx : (V_1.x σ fr).Publishable tr' := app_pub "tdcommit" _ (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hvote
    · exact hr
    · exact htdp) (.inr (by decide))
  have he : (V_1.e σ fr).Publishable tr' := by
    rw [hee]; exact blind_pub hx h1'.1 hbv
  have hv : VoterOK (V_1.e σ fr) tr' := by
    refine ⟨σ.vote, V_1.r fr, V_1.td fr, V_1.b fr, by rw [hee, hxe], Bytes.wellFormed_of_invariant _ _ h1'.1, h1'.2,
      tr.length, actionAt_of_loggedAt hlog (by simp [V_1])⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [V_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hr, htdp⟩
  · intro o ho
    simp only [V_1, List.mem_singleton] at ho
    subst ho
    rw [hpair, show V_1.s σ fr = node "sign_u" [V_1.e σ fr, σ.ltkV] from hsign _ _]
    exact pair_mk he (sign_pub he hk' (.inl ⟨rfl, hv⟩))⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.e, A_1.s σ fr⟫)) (by simp [A_1])
  simp only [Prem.fact, stateInv_In, hpair] at hin
  have hka := hprems (Prem.persistent (LFact.user (Fact.AdminLtk σ.A σ.ltkA))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at hka
  have hka : keyOf adminU σ.ltkA tr := hka
  have hpv := hprems (Prem.persistent (LFact.user (Fact.Pk σ.V pk(σ.ltkV)))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at hpv
  obtain ⟨k, hpk', hkv⟩ : ∃ k, pk(σ.ltkV) = node "pk" [k] ∧ keyOf voterU k tr := hpv
  rw [hpk] at hpk'
  obtain ⟨-, hkk⟩ := node_inj hpk'
  simp only [List.cons.injEq, and_true] at hkk
  subst hkk
  obtain ⟨he, hs'⟩ := pair_pub hin
  rw [show A_1.s σ fr = node "sign_u" [σ.e, σ.ltkV] from hsign _ _] at hs'
  have hv := voter_sign hkv hs'
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [A_1], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · obtain ⟨v, rr, td, b, -, -, -, i, hi⟩ := hv
      exact ⟨i, hi⟩
  · intro o ho
    simp only [A_1, List.mem_singleton] at ho
    subst ho
    rw [hpair, show A_1.d σ fr = node "sign_u" [σ.e, σ.ltkA] from hsign _ _]
    have he' := Bytes.Publishable.mono_fast _ _ _ hle he
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Registered σ.e) (by simp [A_1])
    exact pair_mk he' (sign_pub he' (lift3 hle hka) (.inr ⟨rfl, σ.e, ⟨i, hi⟩, voterOK_later hle hv, .inl rfl⟩))⟩

theorem v2_ok : RuleInv V_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪V_2.e σ fr, V_2.d σ fr⟫)) (by simp [V_2])
  simp only [Prem.fact, stateInv_In, hpair] at hin
  have hst := hprems (Prem.linear (LFact.user (Fact.St_V_1 σ.V σ.vote σ.r σ.b σ.td))) (by simp [V_2])
  simp only [Prem.fact, stateInv_user] at hst
  have hst : σ.r.Publishable tr ∧ σ.td.Publishable tr := hst
  have hpa := hprems (Prem.persistent (LFact.user (Fact.AdminPk σ.A pk(σ.ltkA)))) (by simp [V_2])
  simp only [Prem.fact, stateInv_user] at hpa
  obtain ⟨k, hpk', hka⟩ : ∃ k, pk(σ.ltkA) = node "pk" [k] ∧ keyOf adminU k tr := hpa
  rw [hpk] at hpk'
  obtain ⟨-, hkk⟩ := node_inj hpk'
  simp only [List.cons.injEq, and_true] at hkk
  subst hkk
  have hee : V_2.e σ fr = node "blind" [V_2.x σ fr, σ.b] := hblind _ _
  have hd := (pair_pub hin).2
  rw [show V_2.d σ fr = node "sign_u" [V_2.e σ fr, σ.ltkA] from hsign _ _] at hd
  have hadm := admin_sign hka hd
  -- the administrator's signature of `blind(x, b)`: `blind(x, b)` was registered
  obtain ⟨e, ⟨i, hi⟩, hv, hm⟩ := hadm
  have hve : e = V_2.e σ fr := by
    rcases hm with hm | ⟨x', b', he', hm⟩
    · exact hm.symm
    · obtain ⟨v, rr, td, b, rfl, -⟩ := hv
      obtain ⟨-, hl⟩ := node_inj he'
      simp only [List.cons.injEq, and_true] at hl
      rw [hee, ← hl.1] at hm
      exact absurd (node_inj hm).1 (by decide)
  subst hve
  have hx : (V_2.x σ fr).Publishable tr := app_pub "tdcommit" _ (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact isPub_publishable hwf.1 tr
    · exact hst.1
    · exact hst.2) (.inr (by decide))
  have hadm' : AdminOK (V_2.x σ fr) tr := ⟨_, ⟨i, hi⟩, hv, .inr ⟨V_2.x σ fr, σ.b, hee, rfl⟩⟩
  refine ⟨by simp [eventInv_mkInstance, V_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [V_2, List.mem_singleton] at hc
    subst hc
    refine ⟨σ.b, i, ?_⟩
    rw [← hee]
    exact actionAt_later (Trace.erase.mono _ _ hle) hi
  · intro o ho
    simp only [V_2, List.mem_singleton] at ho
    subst ho
    rw [hpair, show V_2.y σ fr = node "sign_u" [V_2.x σ fr, σ.ltkA] from hsign _ _]
    have hx' := Bytes.Publishable.mono_fast _ _ _ hle hx
    exact pair_mk hx' (sign_pub hx' (lift3 hle hka) (.inr ⟨rfl, adminOK_later hle hadm'⟩))⟩

theorem c1_ok : RuleInv C_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.x, C_1.y σ fr⟫)) (by simp [C_1])
  simp only [Prem.fact, stateInv_In] at hin
  refine ⟨by simp [eventInv_mkInstance, C_1, ActInv.inv], fun tr' hle _ _ => ⟨by simp [C_1], ?_⟩⟩
  intro o ho
  simp only [C_1, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ hle hin⟩

theorem t1_ok : RuleInv T_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hst := hprems (Prem.linear (LFact.user (Fact.P_Ch_Timeliness σ.vote σ.r σ.x))) (by simp [T_1])
  simp only [Prem.fact, stateInv_user] at hst
  have hst : RegB σ.x tr := hst
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [T_1], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [T_1, List.mem_singleton] at ha
    subst ha
    exact hst
  · intro o ho
    simp only [T_1, List.mem_singleton] at ho
    subst ho
    exact isPub_publishable hwf.1 tr'⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, regV_ok⟩
  · exact ⟨_, regA_ok⟩
  · exact ⟨_, v1_ok⟩
  · exact ⟨_, a1_ok.toF⟩
  · exact ⟨_, v2_ok.toF⟩
  · exact ⟨_, c1_ok.toF⟩
  · exact ⟨_, t1_ok.toF⟩

/-! ## The lemmas -/

/-- **`types`**: `A_1` receives the blinded commitment of an earlier `V_1` step. -/
theorem types_proof : types := by
  intro tr h hlin hres e i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨j, hj⟩ : ∃ j, ActionAt (trP.prefix i).erase j (LAction.user (Action.Create_V_1 e)) :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hj', hlt⟩

/-- **`eligibility`**: a published commitment `x` was registered, blinded, before. -/
theorem eligibility_proof : eligibility := by
  intro tr h hlin hres x j hj
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hj
  obtain ⟨b, i, hi⟩ : RegB x (trP.prefix j) := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hi
  obtain ⟨hlt, hi'⟩ := actionAt_prefix hi
  refine ⟨b, i, ?_, hlt⟩
  rw [hblind]
  exact hi'

end Elig

end Okamoto_Eligibilty
