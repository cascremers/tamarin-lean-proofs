/-
  Design document §14 item 37 (D200): the lemmas `types` and `eligibility` of
  `examples/post17/foo_eligibility.spthy` (the FOO voting protocol, with blind signatures as
  `[convergent]` equations), proven with Bob DyLean's methodology, without hypotheses.

  The blinding `blind` gets the role `ibe` with symbols the theory does not use
  (`TamarinDyLean/ProtocolProofs/BlindSig.lean`): `blind(m, b)` is public and reveals `m`, while its factor `b` may
  stay secret. A voter's blinding factor `~b` is secret; its random `~r` and its commitment
  `commit(vote, ~r)` are public. The signature predicate sees the key's usage:
  * under a voter's key, the message is the blinded commitment `e = blind(commit(v, r), b)` of a
    `V_1` step, which logged `Created_vote_V_1(commit(v, r))` and `Created_commit_V_1(e)`, with a
    secret `b` (`VoterOK`);
  * under the administrator's key, it is a registered `e` of that kind, or its commitment
    `commit(v, r)` (`AdminOK`).
  Unblinding needs the factor: `b` is secret, so the attacker cannot unblind a voter's signature, and
  unblinding the administrator's signature of `e` gives the signature of `commit(v, r)`
  (`BlindDropAt`). So `A_1` receives the blinded commitment of a `V_1` step (`types`, first part),
  and a counter's `St_C_1(A, x)` holds an `x` that the administrator's signature covers; the inline
  restriction of `C_2` (`x = commit(open(x, r), r)`) excludes a blinded `x`, so `x` is the commitment
  `commit(vote, r)` of a registered `blind(commit(vote, r), b)` (`eligibility`) and of a `V_1` step
  (`types`, second part).
-/
import Distribution.examples.post17.foo_eligibility.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace FOO_Eligibility

namespace Elig

#tamarin_proof_traces roles [("blind", .ibe "BlindP" "BlindM" "BlindQ"), ("commit", .transp)]

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

def voterU : Usage := { type := "FOOVoterLtk", tag := "", data := none }
def adminU : Usage := { type := "FOOAdminLtk", tag := "", data := none }

theorem voter_ne_admin : voterU ≠ adminU := by simp [voterU, adminU]

section Preds

variable [Bytes.WellFormed.Def] [Bytes.label.Def]

/-- The blinded commitment `m = blind(commit(v, r), b)` of a `V_1` step, with a secret `b`. -/
def VoterOK (m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ v rr b, m = node "blind" [node "commit" [v, rr], b] ∧ b.WellFormed tr ∧ b.label tr = Label.secret ∧
    ∃ i, ActionAt tr.erase i (LAction.user (Action.Created_vote_V_1 (node "commit" [v, rr]))) ∧
      ActionAt tr.erase i (LAction.user (Action.Created_commit_V_1 m))

/-- A registered blinded commitment `e` of a `V_1` step, or its commitment. -/
def AdminOK (m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ e, (∃ i, ActionAt tr.erase i (LAction.user (Action.Registered e))) ∧ VoterOK e tr ∧
    (m = e ∨ ∃ v rr b, e = node "blind" [node "commit" [v, rr], b] ∧ m = node "commit" [v, rr])

variable [Bytes.WellFormed.mono.Proof] [Bytes.label.mono.Proof]

theorem voterOK_later {m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : VoterOK m tr1) : VoterOK m tr2 := by
  obtain ⟨v, rr, b, hm, hw, hl, i, h1, h2⟩ := h
  have hE := Trace.erase.mono _ _ hle
  exact ⟨v, rr, b, hm, Bytes.WellFormed.mono _ _ _ hle hw, by rw [← Bytes.label.mono _ _ _ hle hw]; exact hl,
    i, actionAt_later hE h1, actionAt_later hE h2⟩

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

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk _ k => keyOf voterU k tr
    | .AdminLtk _ k => keyOf adminU k tr
    | .St_V_1 _ vote r _ => vote.Publishable tr ∧ r.Publishable tr
    | .St_V_2 _ _ _ r => r.Publishable tr
    | .St_C_1 _ x => x.Publishable tr ∧ AdminOK x tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk _ k => exact lift3 hle h
    | AdminLtk _ k => exact lift3 hle h
    | St_V_1 _ vote r _ =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | St_V_2 _ _ _ r => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | St_C_1 _ x => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, adminOK_later hle h.2⟩
    | Pk => trivial
    | AdminPk => trivial

/-- `In_A_1(e)`: `e` is the blinded commitment of an earlier `V_1` step; `Out_C_2(x)`: the
    administrator's signature covers `x`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .In_A_1 e => ∃ j, ActionAt tr.erase j (LAction.user (Action.Created_commit_V_1 e))
    | .Out_C_2 x => AdminOK x tr
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem with blind signatures -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- Without the blind-signature and unblinding equations, the theory's equations are known to the
    label theory. -/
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
    the administrator's signature of `blind(commit(v, r), b)` unblinds to that of `commit(v, r)`. -/
theorem blind_drop (tr : ProofTrace) : BlindDropAt "blind" tr := by
  intro k u m r h hr
  rcases h with ⟨hu, v, rr, b, hm, -, hl, -⟩ | ⟨hu, e, hreg, hv, hm⟩
  · obtain ⟨-, hl'⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at hl'
    obtain ⟨-, rfl⟩ := hl'
    exact (secret_not_pub hl hr).elim
  · refine .inr ⟨hu, e, hreg, hv, .inr ?_⟩
    obtain ⟨v, rr, b, rfl, -⟩ := hv
    rcases hm with hm | ⟨v', rr', b', he, hm⟩
    · obtain ⟨-, hl'⟩ := node_inj hm
      simp only [List.cons.injEq, and_true] at hl'
      exact ⟨v, rr, b, rfl, hl'.1⟩
    · exact absurd (node_inj hm).1 (by decide)

theorem blindSyms_eq : sig.blindSyms = ["blind"] := by decide

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_extra sig_known (fun tr _ B hB => by
    rw [blindSyms_eq, List.mem_singleton] at hB; subst hB; exact blind_drop tr)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-! ## Terms -/

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsign (m k : Bytes) : sign_u(m, k) = node "sign_u" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hblind (m r : Bytes) : blind(m, r) = node "blind" [m, r] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hcommit (m r : Bytes) : commit(m, r) = node "commit" [m, r] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _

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

theorem commit_pub {v r : Bytes} {tr : ProofTrace} (hv : v.Publishable tr) (hr : r.Publishable tr) :
    (node "commit" [v, r]).Publishable tr := by
  refine node_publishable ?_ (.inr (by decide))
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hv
  · exact hr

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
    · trivial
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
    · trivial
  · intro o ho
    simp only [Register_Admin_pk, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

/-- `V_1`'s random `~r` is public, its blinding factor `~b` secret. -/
def v1Labels : Nat → (Bytes → Label) × Usage
  | 0 => (fun _ => Label.pub, Usage.nothing)
  | _ => (fun _ => Label.secret, Usage.nothing)

theorem v1_ok : RuleInvF V_1 (fun _ i => v1Labels i) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.V σ.ltkV))) (by simp [V_1])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf voterU σ.ltkV tr := hk
  refine ⟨by simp [eventInv_mkInstance, V_1, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have h0' : (V_1.r fr).Invariant tr' ∧ (V_1.r fr).label tr' = Label.pub := ⟨h0.1, h0.2.1⟩
  have h1' : (V_1.b fr).Invariant tr' ∧ (V_1.b fr).label tr' = Label.secret := ⟨h1.1, h1.2.1⟩
  have hbv : (V_1.b fr).view? AppF = none := view_none_of_fresh bytes_disjoint (hfresh 1 (by decide)).1
  have hxe : V_1.x σ fr = node "commit" [σ.vote, V_1.r fr] := hcommit _ _
  have hee : V_1.e σ fr = node "blind" [V_1.x σ fr, V_1.b fr] := hblind _ _
  have hr : (V_1.r fr).Publishable tr' := pub_pub h0'.1 h0'.2
  have hvote : σ.vote.Publishable tr' := isPub_publishable hwf.2.2 tr'
  have hk' : keyOf voterU σ.ltkV tr' := lift3 hle hk
  have he : (V_1.e σ fr).Publishable tr' := by
    rw [hee, hxe]; exact blind_pub (commit_pub hvote hr) h1'.1 hbv
  have hv : VoterOK (V_1.e σ fr) tr' := by
    refine ⟨σ.vote, V_1.r fr, V_1.b fr, by rw [hee, hxe], Bytes.wellFormed_of_invariant _ _ h1'.1, h1'.2,
      tr.length, ?_, actionAt_of_loggedAt hlog (by simp [V_1])⟩
    have := actionAt_of_loggedAt hlog (a := Action.Created_vote_V_1 (V_1.x σ fr)) (by simp [V_1])
    rw [hxe] at this
    exact this
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [V_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hvote, hr⟩
  · intro o ho
    simp only [V_1, List.mem_singleton] at ho
    subst ho
    rw [hpair, show V_1.s σ fr = node "sign_u" [V_1.e σ fr, σ.ltkV] from hsign _ _]
    exact pair_mk he (sign_pub he hk' (.inl ⟨rfl, hv⟩))⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.e, sign_u(σ.e, σ.ltkV)⟫)) (by simp [A_1])
  simp only [Prem.fact, stateInv_In, hpair, hsign] at hin
  have hka := hprems (Prem.persistent (LFact.user (Fact.AdminLtk σ.A σ.ltkA))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at hka
  have hka : keyOf adminU σ.ltkA tr := hka
  have hkv := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.V σ.ltkV))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at hkv
  have hkv : keyOf voterU σ.ltkV tr := hkv
  obtain ⟨he, hs'⟩ := pair_pub hin
  have hv := voter_sign hkv hs'
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [A_1], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · obtain ⟨v, rr, b, -, -, -, i, -, hi⟩ := hv
      exact ⟨i, hi⟩
  · intro o ho
    simp only [A_1, List.mem_singleton] at ho
    subst ho
    simp only [A_1.d, hpair, hsign]
    have he' := Bytes.Publishable.mono_fast _ _ _ hle he
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Registered σ.e) (by simp [A_1])
    exact pair_mk he' (sign_pub he' (lift3 hle hka) (.inr ⟨rfl, σ.e, ⟨i, hi⟩, voterOK_later hle hv, .inl rfl⟩))⟩

theorem v2_ok : RuleInv V_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪V_2.e σ fr, sign_u(V_2.e σ fr, σ.ltkA)⟫)) (by simp [V_2])
  simp only [Prem.fact, stateInv_In, V_2.e, hpair, hsign, hblind, hcommit] at hin
  have hst := hprems (Prem.linear (LFact.user (Fact.St_V_1 σ.V σ.vote σ.r σ.b))) (by simp [V_2])
  simp only [Prem.fact, stateInv_user] at hst
  have hst : σ.vote.Publishable tr ∧ σ.r.Publishable tr := hst
  have hka := hprems (Prem.persistent (LFact.user (Fact.AdminLtk σ.A σ.ltkA))) (by simp [V_2])
  simp only [Prem.fact, stateInv_user] at hka
  have hka : keyOf adminU σ.ltkA tr := hka
  have hadm := admin_sign hka (pair_pub hin).2
  have hx : AdminOK (node "commit" [σ.vote, σ.r]) tr := by
    obtain ⟨e, hreg, hv, hm⟩ := hadm
    refine ⟨e, hreg, hv, .inr ?_⟩
    obtain ⟨v, rr, b, rfl, -⟩ := hv
    rcases hm with hm | ⟨v', rr', b', -, hm⟩
    · obtain ⟨-, hl⟩ := node_inj hm
      simp only [List.cons.injEq, and_true] at hl
      exact ⟨v, rr, b, rfl, hl.1⟩
    · exact absurd (node_inj hm).1 (by decide)
  refine ⟨by simp [eventInv_mkInstance, V_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [V_2, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle hst.2
  · intro o ho
    simp only [V_2, List.mem_singleton] at ho
    subst ho
    simp only [V_2.x, V_2.y, hpair, hsign, hcommit]
    have hc := commit_pub (Bytes.Publishable.mono_fast _ _ _ hle hst.1) (Bytes.Publishable.mono_fast _ _ _ hle hst.2)
    exact pair_mk hc (sign_pub hc (lift3 hle hka) (.inr ⟨rfl, adminOK_later hle hx⟩))⟩

theorem c1_ok : RuleInv C_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.x, C_1.y σ fr⟫)) (by simp [C_1])
  simp only [Prem.fact, stateInv_In] at hin
  have hka := hprems (Prem.persistent (LFact.user (Fact.AdminLtk σ.A σ.ltkA))) (by simp [C_1])
  simp only [Prem.fact, stateInv_user] at hka
  have hka : keyOf adminU σ.ltkA tr := hka
  have hin2 := hin
  simp only [C_1.y, hpair, hsign] at hin2
  obtain ⟨hx, hs'⟩ := pair_pub hin2
  have hadm := admin_sign hka hs'
  refine ⟨by simp [eventInv_mkInstance, C_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [C_1, List.mem_singleton] at hc
    subst hc
    exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hx, adminOK_later hle hadm⟩
  · intro o ho
    simp only [C_1, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle hin⟩

theorem v3_ok : RuleInv V_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hst := hprems (Prem.linear (LFact.user (Fact.St_V_2 σ.V σ.A σ.vote σ.r))) (by simp [V_3])
  simp only [Prem.fact, stateInv_user] at hst
  have hst : σ.r.Publishable tr := hst
  refine ⟨by simp [eventInv_mkInstance, V_3, ActInv.inv], fun tr' hle _ _ => ⟨by simp [V_3], ?_⟩⟩
  intro o ho
  simp only [V_3, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ hle hst⟩

theorem c2_ok : RuleInv C_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In σ.r)) (by simp [C_2])
  simp only [Prem.fact, stateInv_In] at hin
  have hst := hprems (Prem.linear (LFact.user (Fact.St_C_1 σ.A σ.x))) (by simp [C_2])
  simp only [Prem.fact, stateInv_user] at hst
  have hst : σ.x.Publishable tr ∧ AdminOK σ.x tr := hst
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [C_2], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · exact hst.2
    · trivial
  · intro o ho
    simp only [C_2, List.mem_singleton] at ho
    subst ho
    refine app_publishable_extra sig_known (fun B hB => ?_) "open" [σ.x, σ.r] ?_ (.inr (by decide)) (.inl rfl) (.inl rfl)
    · rw [blindSyms_eq, List.mem_singleton] at hB; subst hB; exact blind_drop _
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Bytes.Publishable.mono_fast _ _ _ hle hst.1
      · exact Bytes.Publishable.mono_fast _ _ _ hle hin⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, regV_ok⟩
  · exact ⟨_, regA_ok⟩
  · exact ⟨_, v1_ok⟩
  · exact ⟨_, a1_ok.toF⟩
  · exact ⟨_, v2_ok.toF⟩
  · exact ⟨_, c1_ok.toF⟩
  · exact ⟨_, v3_ok.toF⟩
  · exact ⟨_, c2_ok.toF⟩

/-! ## The lemmas -/

/-- A step of `C_2` logged `Out_C_2(x)` at `i`, and with it the inline restriction's action:
    `x = commit(open(x, r), r)`. -/
theorem c2_restr {tr : ExecTrace} (h : tr.Reachable transition) (hres : Restrictions tr) {i : Nat} {a : Action}
    (hi : ActionAt tr i (LAction.user a)) (ha : (∃ x, a = Action.Out_C_2 x) ∨ ∃ v, a = Action.VotePublished v) :
    ∃ x r, ActionAt tr i (LAction.user (Action.Out_C_2 x)) ∧ x = node "commit" [«open»(x, r), r] ∧
      (∀ v, a = Action.VotePublished v → v = «open»(x, r)) ∧ (∀ x', a = Action.Out_C_2 x' → x' = x) := by
  obtain ⟨r, σ, b, hr, -, hact, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha with ⟨x, rfl⟩ | ⟨v, rfl⟩
  all_goals first
    | (simp only [Register_Voter_pk, Register_Admin_pk, V_1, A_1, V_2, C_1, V_3, List.mem_cons,
        List.not_mem_nil, reduceCtorEq, or_self] at hact; done)
    | skip
  all_goals
    have h1 := hall (Action.Out_C_2 σ.x) (by
      show _ ∈ [_, _, _]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h2 := hall (Action.Restr_C_2_1 σ.x commit(«open»(σ.x, σ.r), σ.r)) (by
      show _ ∈ [_, _, _]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have he := hres.1 _ _ _ h2
    rw [hcommit] at he
    change _ ∈ [_, _, _] at hact
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      Action.Out_C_2.injEq, Action.VotePublished.injEq, false_or] at hact
    refine ⟨σ.x, σ.r, h1, he, ?_, ?_⟩
    · intro v' hv'
      first | (cases hv'; exact hact) | cases hv'
    · intro x' hx'
      first | (cases hx'; exact hact.symm) | (cases hx'; exact hact) | cases hx'

/-- **`types`**: `A_1` receives the blinded commitment of an earlier `V_1` step, and the `x` of a
    `C_2` step is the commitment of an earlier `V_1` step. -/
theorem types_proof : types := by
  intro tr h hlin hres
  refine ⟨fun e i hi => ?_, fun v i hi => ?_⟩
  · obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
    obtain ⟨ri, hri, hmem⟩ := hi
    obtain ⟨j, hj⟩ : ∃ j, ActionAt (trP.prefix i).erase j (LAction.user (Action.Created_commit_V_1 e)) :=
      Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
    rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact ⟨j, hj', hlt⟩
  · obtain ⟨x, r, -, hx, -, hxv⟩ := c2_restr h hres hi (.inl ⟨v, rfl⟩)
    have hvx : v = x := hxv v rfl
    subst hvx
    obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
    obtain ⟨ri, hri, hmem⟩ := hi
    have hadm : AdminOK v (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
    obtain ⟨e, -, ⟨v', rr, b, rfl, -, -, j, hj, -⟩, hm⟩ := hadm
    rcases hm with rfl | ⟨v'', rr'', b'', he, rfl⟩
    · exact absurd (node_inj hx).1 (by decide)
    · obtain ⟨-, hl⟩ := node_inj he
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨hc, -⟩ := hl
      rw [← hc]
      rw [Trace.erase_prefix] at hj
      obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
      exact ⟨j, hj', hlt⟩

/-- **`eligibility`**: a published vote was registered, blinded with its commitment, before. -/
theorem eligibility_proof : eligibility := by
  intro tr h hlin hres vote j hj
  obtain ⟨x, r, hx1, hx, hv, -⟩ := c2_restr h hres hj (.inr ⟨vote, rfl⟩)
  obtain rfl := hv vote rfl
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hx1
  have hadm : AdminOK x (trP.prefix j) := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hmem
  obtain ⟨e, ⟨i, hi⟩, ⟨v', rr, b, rfl, -⟩, hm⟩ := hadm
  rcases hm with rfl | ⟨v'', rr'', b'', he, rfl⟩
  · exact absurd (node_inj hx).1 (by decide)
  · obtain ⟨-, hl⟩ := node_inj he
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨-, hl3⟩ := node_inj hl.1
    simp only [List.cons.injEq, and_true] at hl3
    obtain ⟨-, hl2⟩ := node_inj hx
    simp only [List.cons.injEq, and_true] at hl2
    rw [Trace.erase_prefix] at hi
    obtain ⟨hlt, hi'⟩ := actionAt_prefix hi
    refine ⟨rr, b, i, ?_, hlt⟩
    rw [hblind, hcommit, ← hl2.1, ← hl3.1]
    exact hi'

end Elig

end FOO_Eligibility
