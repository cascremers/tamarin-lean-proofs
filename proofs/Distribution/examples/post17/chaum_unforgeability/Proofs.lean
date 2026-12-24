/-
  Design document §14 item 37 (D200): the lemma `unforgeability` of
  `examples/post17/chaum_unforgeability.spthy` (Chaum's on-line e-cash protocol, with blind
  signatures as `[convergent]` equations), proven with Bob DyLean's methodology, without hypotheses.

  The equation `unblind(sign_u(blind(m, r), k), r) = sign_u(m, k)` is not known to the label theory
  of `Labels.lean`; `TamarinDyLean/ProtocolProofs/BlindSig.lean` adds it: `sign_u` reveals its message (role
  `recSig`), `blind` is a pair (role `transp`), and the signature predicate must be closed under
  unblinding (`BlindDropAt`). Here the signature predicate of every key says that the message is a
  withdrawn coin `x` (an atom for which the bank logged `Withdraw(x)`) or a blinding `blind(x, r)` of
  one; unblinding `blind(x, r)` gives `x`. The bank's key is secret, so a seller's `S_1` that accepts
  `<x, sign_u(x, ltkB)>` for a fresh `x` sees a withdrawn coin, and so does the `S_2` that logs
  `Spend(x)`. A second `Spend(x)` would consume a second `Private_Ch(x)`, stored by a second `B_2`
  that logged `Deposited(x)`, which the restriction `BankOnlyAcceptsOnce` excludes.
-/
import Distribution.examples.post17.chaum_unforgeability.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace Chaum_Unforgeability

namespace Unforge

#tamarin_proof_traces roles [("blind", .transp)]

#tamarin_disjointness

/-- A withdrawn coin `x`: an atom, for which the bank logged `Withdraw(x)`. -/
def Withdrawn (x : Bytes) (E : ExecTrace) : Prop :=
  x.view? AppF = none ∧ ∃ i, ActionAt E i (LAction.user (Action.Withdraw x))

theorem withdrawn_later {x : Bytes} {E1 E2 : ExecTrace} (hle : E1 ≤ E2) (h : Withdrawn x E1) : Withdrawn x E2 :=
  ⟨h.1, let ⟨i, hi⟩ := h.2; ⟨i, actionAt_later hle hi⟩⟩

/-- The bank signs withdrawn coins and their blindings (the signature predicate sees the message). -/
instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK _ _ m tr := ∃ x, Withdrawn x tr.erase ∧ (m = x ∨ ∃ r, m = node "blind" [x, r])
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    obtain ⟨x, hx, hm⟩ := h
    exact ⟨x, withdrawn_later (Trace.erase.mono _ _ hle) hx, hm⟩)

#tamarin_proof_bytes

/-- A bank's key: secret. -/
def bankKey (k : Bytes) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = Label.secret

theorem bankKey_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : bankKey k tr1) : bankKey k tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Bank_Ltk _ k => bankKey k tr
    | .Bank_Pk _ p => ∃ k, p = node "pk" [k] ∧ bankKey k tr
    | .St_S_1 _ x => Withdrawn x tr.erase
    | .Private_Ch _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Bank_Ltk _ k => exact bankKey_later hle h
    | Bank_Pk _ p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, bankKey_later hle hk⟩
    | St_S_1 _ x => exact withdrawn_later (Trace.erase.mono _ _ hle) h
    | Private_Ch _ => trivial

/-- `Spend(x)`: `x` is a withdrawn coin. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Spend x => Withdrawn x tr.erase
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem with blind signatures -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- Without the blind-signature equation, the theory's equations are known to the label theory. -/
theorem sig_known : KnownEqs (sig.keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

/-- The signature predicate is closed under unblinding: `blind(x, r)` unblinds to the coin `x`. -/
theorem blind_drop (tr : ProofTrace) (_ : tr.Invariant) (B : String) : BlindDropAt B tr := by
  intro k u m r h _
  obtain ⟨x, hx, hm⟩ := h
  rcases hm with hm | ⟨r', hm⟩
  · have hv := hx.1
    rw [← hm, node_view] at hv
    cases hv
  · obtain ⟨-, hl⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at hl
    exact ⟨x, hx, .inl hl.1⟩

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_extra sig_known (fun tr hinv B _ => blind_drop tr hinv B)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-! ## Terms -/

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsign (m k : Bytes) : sign_u(m, k) = node "sign_u" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hblind (m r : Bytes) : blind(m, r) = node "blind" [m, r] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem sign_role : AppRoles.role "sign_u" = some .recSig := by decide

/-- A secret key is not publishable. -/
theorem bankKey_not_pub {k : Bytes} {tr : ProofTrace} (hk : bankKey k tr) (hp : (k.label tr).CanFlow Label.pub tr.erase) :
    False := by
  have hc := corrupt_of_canFlow hp
  rw [hk.2] at hc
  exact hc

/-- A publishable signature under a bank's key signs a withdrawn coin or a blinding of one. -/
theorem sign_pred {m k : Bytes} {tr : ProofTrace} (hk : bankKey k tr) (h : (node "sign_u" [m, k]).Publishable tr) :
    ∃ x, Withdrawn x tr.erase ∧ (m = x ∨ ∃ r, m = node "blind" [x, r]) := by
  have hi := h.1
  rw [node_Invariant, shape_role sign_role (by decide)] at hi
  simp only [roleShape, invExtra] at hi
  rcases hi.2 with hp | hp
  · exact hp
  · exact (bankKey_not_pub hk hp.2).elim

/-- A publishable pair has publishable components. -/
theorem pair_pub {a b : Bytes} {tr : ProofTrace} (h : (node "pair" [a, b]).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨node_args_publishable (by decide) (by unfold shape; simp [reserved]) (by decide) h a (by simp),
    node_args_publishable (by decide) (by unfold shape; simp [reserved]) (by decide) h b (by simp)⟩

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInvF Register_pk_Bank (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk_Bank, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hk : bankKey (Register_pk_Bank.ltkB fr) tr' := ⟨h0.1, h0.2.1⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk_Bank, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hk
    · exact ⟨_, hpk _, hk⟩
  · intro o ho
    simp only [Register_pk_Bank, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In blind(σ.x, σ.r))) (by simp [B_1])
  simp only [Prem.fact, stateInv_In] at hin
  have hk := hprems (Prem.persistent (LFact.user (Fact.Bank_Ltk σ.B σ.ltkB))) (by simp [B_1])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : bankKey σ.ltkB tr := hk
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [B_1], ?_⟩⟩
  intro o ho
  simp only [B_1, List.mem_singleton] at ho
  subst ho
  have hin' := Bytes.Publishable.mono_fast _ _ _ hle hin
  have hk' := bankKey_later hle hk
  rw [hblind] at hin' ⊢
  rw [hsign]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Withdraw σ.x) (by simp [B_1])
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hin'.1
    · exact hk'.1
  · rw [shape_role sign_role (by decide)]
    simp only [roleShape, invExtra]
    exact .inl ⟨σ.x, ⟨view_none_of_fresh bytes_disjoint hwf.1, i, hi⟩, .inr ⟨σ.r, rfl⟩⟩
  · rw [node_label, labelRule_recSig sign_role (by decide)]
    exact hin'.2⟩

theorem s1_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.x, sign_u(σ.x, σ.ltkB)⟫)) (by simp [S_1])
  simp only [Prem.fact, stateInv_In] at hin
  have hk := hprems (Prem.persistent (LFact.user (Fact.Bank_Pk σ.B pk(σ.ltkB)))) (by simp [S_1])
  simp only [Prem.fact, stateInv_user] at hk
  obtain ⟨k, hpk', hk⟩ : ∃ k, pk(σ.ltkB) = node "pk" [k] ∧ bankKey k tr := hk
  rw [hpk] at hpk'
  obtain ⟨-, hkk⟩ := node_inj hpk'
  simp only [List.cons.injEq, and_true] at hkk
  subst hkk
  have hw : Withdrawn σ.x tr.erase := by
    have hin2 := hin
    rw [hsign, hpair] at hin2
    obtain ⟨x, hx, hm⟩ := sign_pred hk (pair_pub hin2).2
    rcases hm with rfl | ⟨r, hm⟩
    · exact hx
    · have hv := view_none_of_fresh bytes_disjoint hwf.1
      rw [hm, node_view] at hv
      cases hv
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [S_1, List.mem_singleton] at hc
    subst hc
    exact withdrawn_later (Trace.erase.mono _ _ hle) hw
  · intro o ho
    simp only [S_1, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle hin⟩

theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, B_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [B_2]⟩⟩
  intro c hc
  simp only [B_2, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem s2_ok : RuleInv S_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hst := hprems (Prem.linear (LFact.user (Fact.St_S_1 σ.B σ.x))) (by simp [S_2])
  simp only [Prem.fact, stateInv_user] at hst
  have hst : Withdrawn σ.x tr.erase := hst
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [S_2], by simp [S_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [S_2, List.mem_singleton] at ha
  subst ha
  exact hst⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, b1_ok.toF⟩
  · exact ⟨_, s1_ok.toF⟩
  · exact ⟨_, b2_ok.toF⟩
  · exact ⟨_, s2_ok.toF⟩

/-! ## One `Spend` per coin -/

#tamarin_origin_kit

/-- The handle of the `Private_Ch(x)` that a step of `S_2` consumes. -/
theorem s2_handle {es pre : List (Entry Fact Action)} {σ : S_2.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_2 σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.Private_Ch σ.x))) ∧ (S_2.instAt σ hs pre.length).linear[0]? = some u := by
  have hln : hs.length = 2 := by have := h.checks.1; simpa [S_2] using this
  match hs, hln, h with
  | [u0, u1], _, h =>
    obtain ⟨-, hu⟩ := h.prem _ (List.getElem_mem (n := 0) (by simp [S_2]))
    simp only [S_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    exact ⟨u0, hu, by simp [Rule.instAt, mkInstance, S_2, Prem.isLinear]⟩

/-- A `Spend(x)` is logged by a step of `S_2` for `x`. -/
theorem spend_origin {es : List (Entry Fact Action)} (hes : ReachableE rules es) {j : Nat} {x : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Spend x))) :
    ∃ pre σ hs, StepAt rules es pre S_2 σ hs ∧ j = pre.length ∧ σ.x = x := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl <;>
    simp [Register_pk_Bank, B_1, S_1, B_2, S_2] at hact
  exact ⟨pre, σ, hs, hstep, by simp [S_2], hact.symm⟩

/-- **One `Spend` per coin**: two steps of `S_2` for `x` consume `Private_Ch(x)` facts stored by
    steps of `B_2` that logged `Deposited(x)`; the restriction makes them one step, so the two
    steps consume one handle and are one step. -/
theorem spend_unique {tr : ExecTrace} (hr : tr.Reachable transition) (hlin : Linear Action tr)
    (hres : Restrictions tr) {x : Bytes} {j l : Nat}
    (hj : ActionAt tr j (LAction.user (Action.Spend x))) (hl : ActionAt tr l (LAction.user (Action.Spend x))) :
    j = l := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hL : LinearE es := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, σ, hs, h1, rfl, hx⟩ := spend_origin hes hj
  obtain ⟨pre', σ', hs', h2, rfl, hx'⟩ := spend_origin hes hl
  obtain ⟨u, hu, hk⟩ := s2_handle h1
  obtain ⟨u', hu', hk'⟩ := s2_handle h2
  obtain ⟨p, σb, hsb, hb, rfl, hbx⟩ := origin_Private_Ch hes hu
  obtain ⟨p', σb', hsb', hb', rfl, hbx'⟩ := origin_Private_Ch hes hu'
  have hd : ∀ {p : List (Entry Fact Action)} {σb : B_2.Vars} {hsb : List Nat}, StepAt rules es p B_2 σb hsb →
      ActionAt (build es) p.length (LAction.user (Action.Deposited σb.x)) := by
    intro p σb hsb hb
    refine (actionAt_build trace_disjoint es _ _).2 ⟨_, by simpa [B_2] using hb.event, ?_⟩
    simp [Rule.instAt, mkInstance]
  have he : p.length = p'.length :=
    hres.1 x _ _ ⟨by rw [← hx, ← hbx]; exact hd hb, by rw [← hx', ← hbx']; exact hd hb'⟩
  have huu : p.length + B_2.nFresh + 1 + 0 = p'.length + B_2.nFresh + 1 + 0 := by rw [he]
  rw [huu] at hk
  exact StepAt.same_of_linear hL h1 h2 hk hk'

/-- **`unforgeability`**: a spent coin was withdrawn before, and is spent once. -/
theorem unforgeability_proof : unforgeability := by
  intro tr h hlin hres x j hj
  have hu := fun l (hl : ActionAt tr l (LAction.user (Action.Spend x))) => spend_unique h hlin hres hj hl
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hj
  have hw : Withdrawn x (trP.prefix j).erase := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hmem
  obtain ⟨-, i, hi⟩ := hw
  rw [Trace.erase_prefix] at hi
  obtain ⟨hlt, hi'⟩ := actionAt_prefix hi
  exact ⟨i, hi', hlt, fun ⟨l, hl, hne⟩ => hne (hu l hl).symm⟩

end Unforge

end Chaum_Unforgeability
