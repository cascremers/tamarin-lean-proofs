/-
  Design document §16 (D70): the lemmas `correct_dolevyao` and `force_nonce_ordering` of
  `examples/csf17/counter-protocol.spthy`, proven with Bob DyLean's methodology, without hypotheses
  (as for `commitment-protocol`, `Csf17CommitmentDYProofs`).

  An agent key `k` has the label that is corrupt once `Compromise(pk(k))` is logged; nonces,
  counters and identifiers are public. The signature predicate says that a signed message
  `<'2', pkI, pkR, ni, nr, src>` is the initiator's: `Session('I', <pkI, pkR>, <ni, nr>, src)` was
  logged. The check `Eq(verify(…), true)` is a restriction, so the action invariant of
  `Session('R', …)` is conditional on it.

  For `force_nonce_ordering`, a nonce `x` of `Gen(x)` has the label that is corrupt once `Gen(x)` is
  logged (`genLabel`): it is publishable only after its step. The nonces of `Session` and the first
  nonce of `Nonces` are publishable when logged, so their `Gen` came before. (`R_m1` logs `Gen(~nr)`
  and `Nonces(~id, ni, ~nr)`: the received `ni` is publishable before the step's `Gen(~nr)`, so
  `ni ≠ ~nr`; a label `pub` for the nonces could not show this.)

  (This proof uses its own copy of the theory. `Distribution/examples/csf17/counter_protocol/CounterProtocolProofs.lean`
  proves other lemmas of the same theory, with the same generated proof setup.)
-/
import Distribution.examples.csf17.counter_protocol.DyLeanTheory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace counter_example

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- The initiator sent `<'2', pkI, pkR, ni, nr, src>`. -/
def initSigned (m : Bytes) (tr : ExecTrace) : Prop :=
  ∀ pkI pkR ni nr src, m = ⟪pub "2", pkI, pkR, ni, nr, src⟫ →
    ∃ j, ActionAt tr j (LAction.user (Action.Session (pub "I") ⟪pkI, pkR⟫ ⟪ni, nr⟫ src))

theorem initSigned_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : initSigned m tr1) :
    initSigned m tr2 := by
  intro pkI pkR ni nr src hm
  obtain ⟨j, hj⟩ := h pkI pkR ni nr src hm
  exact ⟨j, actionAt_later hle hj⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := initSigned m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact initSigned_later (Trace.erase.mono tr1 tr2 hle) h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of an agent key `x`: corrupt once `Compromise(pk(x))` is logged. -/
def compLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Compromise pk(x)))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- The label of a nonce `x`: corrupt once `Gen(x)` is logged. -/
def genLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Gen x))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- An agent key. -/
def agentKey (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = compLabel k ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_AgentKey k => agentKey k tr
    | .St_I _ ltkI pkR x ic => agentKey ltkI tr ∧ pkR.Publishable tr ∧
        (∀ ni, x = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ ic.Publishable tr
    | .St_R _ ltkR pkI x rc => agentKey ltkR tr ∧ (∃ kI, pkI = pk(kI) ∧ agentKey kI tr) ∧
        (∀ ni nr, x = ⟪pub "m2", ni, nr⟫ → ni.Publishable tr ∧ nr.Publishable tr) ∧ rc.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact lift3 hle h
      | (obtain ⟨h1, h2, h3, h4⟩ := h
         exact ⟨lift3 hle h1, Bytes.Publishable.mono_fast _ _ _ hle h2,
           fun ni hx => Bytes.Publishable.mono_fast _ _ _ hle (h3 ni hx), Bytes.Publishable.mono_fast _ _ _ hle h4⟩)
      | (obtain ⟨h1, ⟨kI, hkI, h2⟩, h3, h4⟩ := h
         exact ⟨lift3 hle h1, ⟨kI, hkI, lift3 hle h2⟩, fun ni nr hx => (h3 ni nr hx).imp
           (Bytes.Publishable.mono_fast _ _ _ hle) (Bytes.Publishable.mono_fast _ _ _ hle),
           Bytes.Publishable.mono_fast _ _ _ hle h4⟩)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Gen x => x = freshAt (tr.length - 1) ∧ 1 ≤ tr.length ∧ x.Invariant tr ∧ x.label tr = genLabel x
    | .Nonces _ ni _ => ni.Publishable tr
    | .Session r k d c => (∀ ni nr, d = ⟪ni, nr⟫ → ni.Publishable tr ∧ nr.Publishable tr) ∧
        (r = pub "R" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
          (∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "I") k d c))) ∨
          ∃ key j, ActionAt tr.erase j (LAction.user (Action.Compromise key)))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsign (m k : Bytes) : sign(m, k) = node "sign" [m, k] := app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)
theorem hS (x : Bytes) : S(x) = node "S" [x] := app_free sig_known rfl (by decide)

theorem S_pub {x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : S(x).Publishable tr := by
  rw [hS]; exact node_publishable (by simp [h])

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [hpk, hpk] at h; simpa using (node_inj h).2

theorem sign_inj {a b c d : Bytes} (h : sign(a, b) = sign(c, d)) : a = c ∧ b = d := by
  rw [hsign, hsign] at h; simpa using (node_inj h).2

theorem pub_ne_pair {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem pair_inj' {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- A nonce after its `Gen` is publishable. -/
theorem gen_pub {x : Bytes} {tr : ProofTrace} {j : Nat} (hi : x.Invariant tr) (hl : x.label tr = genLabel x)
    (hj : ActionAt tr.erase j (LAction.user (Action.Gen x))) : x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun trL hL _ => ⟨j, actionAt_later hL hj⟩⟩

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

theorem pk_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr) : pk(x).Publishable tr := by
  rw [hpk]; exact pk_publishable h

/-- A signature under a publishable key is publishable. -/
theorem sign_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Publishable tr) :
    sign(m, k).Publishable tr := by
  rw [hsign]; exact sign_publishable hm.1 hk.1 (.inr hk)

/-- `verify(s, m, p) = true`: `s = sign(m, k)` and `p = pk(k)`. -/
theorem verify_true {s m p : Bytes} (h : verify(s, m, p) = true()) :
    ∃ k, s = sign(m, k) ∧ p = pk(k) := by
  rw [htrue] at h
  rcases app_verify sig_known rfl s m p with ⟨k, hs, hp, -⟩ | hv
  · exact ⟨k, by rw [hsign]; exact hs, by rw [hpk]; exact hp⟩
  · rw [hv] at h
    exact absurd (node_inj h).1 (by decide)

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInv RegisterKey (fun _ _ => (fun x => compLabel x, Usage.nothing)) := ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨by simp [eventInv_mkInstance, RegisterKey, ActInv.inv], fun tr' hle _ _ => ?_⟩
    have h0 := lift3 hle (hfr 0 (by decide))
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [RegisterKey, List.mem_singleton] at hc
      subst hc
      exact h0
    · intro o ho
      simp only [RegisterKey, List.mem_singleton] at ho
      subst ho
      exact pk_pub h0.1⟩

theorem compromise_ok : RuleInv CompromiseKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have hk := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltk))) (by simp [CompromiseKey])
    simp only [Prem.fact, stateInv_user] at hk
    have hk : agentKey σ.ltk tr := hk
    refine ⟨by simp [eventInv_mkInstance, CompromiseKey, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [CompromiseKey], ?_⟩⟩
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    have hk' := lift3 hle hk
    intro o ho
    simp only [CompromiseKey, List.mem_singleton] at ho
    subst ho
    refine ⟨hk'.1, ?_⟩
    rw [hk'.2.1]
    exact fun trL hL _ => ⟨j, actionAt_later hL (hj _ (by simp [CompromiseKey]))⟩⟩

theorem bindInit_ok : RuleInv BindState_Init (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have ha := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [BindState_Init])
  have hb := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [BindState_Init])
  simp only [Prem.fact, stateInv_user] at ha hb
  have ha : agentKey σ.ltkA tr := ha
  have hb : agentKey σ.ltkB tr := hb
  refine ⟨by simp [eventInv_mkInstance, BindState_Init, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BindState_Init]⟩⟩
  intro c hc
  simp only [BindState_Init, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 hle ha, pk_pub (lift3 hle hb).1, fun ni hx => (pub_ne_pair hx).elim, pub_publishable _ _⟩⟩

theorem bindResp_ok : RuleInv BindState_Resp (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have ha := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [BindState_Resp])
  have hb := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [BindState_Resp])
  simp only [Prem.fact, stateInv_user] at ha hb
  have ha : agentKey σ.ltkA tr := ha
  have hb : agentKey σ.ltkB tr := hb
  refine ⟨by simp [eventInv_mkInstance, BindState_Resp, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BindState_Resp]⟩⟩
  intro c hc
  simp only [BindState_Resp, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 hle ha, ⟨σ.ltkB, rfl, lift3 hle hb⟩, fun ni nr hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim,
    pub_publishable _ _⟩⟩

theorem im0_ok : RuleInvF I_m0 (fun _ _ => (fun x => genLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkI σ.pkR (pub "m0") σ.ic))) (by simp [I_m0])
  simp only [Prem.fact, stateInv_user] at h
  have h : agentKey σ.ltkI tr ∧ σ.pkR.Publishable tr ∧
      (∀ ni, pub "m0" = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ σ.ic.Publishable tr := h
  obtain ⟨hI, hpR, -, hic⟩ := h
  have hf0 := hfr 0 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 1) := (hfresh 0 (by decide)).2
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hx0 ▸ Bytes.wellFormed_of_invariant _ _ hf0.1)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_m0, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨hx0, by omega, hf0.1, hf0.2.1⟩
  have h0 := lift3 hle hf0
  have hni : (fr[0]).Publishable tr' := gen_pub h0.1 h0.2.1 (actionAt_of_loggedAt hlog (by simp [I_m0] <;> rfl))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_m0, List.mem_singleton] at hc
    subst hc
    refine ⟨lift3 hle hI, Bytes.Publishable.mono_fast _ _ _ hle hpR, fun ni hx => ?_,
      Bytes.Publishable.mono_fast _ _ _ hle hic⟩
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and] at this
    rw [← this]
    exact hni
  · intro o ho
    simp only [I_m0, List.mem_singleton] at ho
    subst ho
    exact hni⟩

theorem rm1_ok : RuleInvF R_m1 (fun _ _ => (fun x => genLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_R σ.id σ.ltkR σ.pkI (pub "m1") σ.rc))) (by simp [R_m1])
  have h2 := hprems (Prem.linear (LFact.In σ.ni)) (by simp [R_m1])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkR tr ∧ (∃ kI, σ.pkI = pk(kI) ∧ agentKey kI tr) ∧
      (∀ ni nr, pub "m1" = ⟪pub "m2", ni, nr⟫ → ni.Publishable tr ∧ nr.Publishable tr) ∧
      σ.rc.Publishable tr := h1
  obtain ⟨hR, ⟨kI, hkI, hI⟩, -, hrc⟩ := h1
  have hf0 := hfr 0 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 1) := (hfresh 0 (by decide)).2
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hx0 ▸ Bytes.wellFormed_of_invariant _ _ hf0.1)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_m1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨hx0, by omega, hf0.1, hf0.2.1⟩
  have h0 := lift3 hle hf0
  have hnr : (fr[0]).Publishable tr' := gen_pub h0.1 h0.2.1 (actionAt_of_loggedAt hlog (by simp [R_m1] <;> rfl))
  have hR' := lift3 hle hR
  have hni := Bytes.Publishable.mono_fast _ _ _ hle h2
  have hrc' := Bytes.Publishable.mono_fast _ _ _ hle hrc
  have hpI : σ.pkI.Publishable tr' := by rw [hkI]; exact pk_pub (lift3 hle hI).1
  have hm1 : ⟪pub "1", pk(σ.ltkR), σ.pkI, σ.ni, fr[0], S(σ.rc)⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hR'.1, hpI, hni, hnr, S_pub hrc'⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [R_m1, List.mem_singleton] at hc
    subst hc
    refine ⟨hR', ⟨kI, hkI, lift3 hle hI⟩, fun ni nr hx => ?_, S_pub hrc'⟩
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨hni, hnr⟩
  · intro o ho
    simp only [R_m1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm1, ?_⟩
    rw [hsign]
    refine sign_publishable hm1.1 hR'.1 (.inl fun pkI pkR ni nr src hm => ?_)
    exact absurd (tuple_head hm) (pub_ne (by decide))⟩

theorem im2_ok : RuleInv I_m2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkI σ.pkR ⟪pub "m2", σ.ni⟫ σ.ic))) (by simp [I_m2])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr,
    σ.src⟫, σ.sig⟫)) (by simp [I_m2])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkI tr ∧ σ.pkR.Publishable tr ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ σ.ic.Publishable tr := h1
  obtain ⟨hI, hpR, hn, hic⟩ := h1
  have hm1 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr, σ.src⟫ (by simp)
  have hnr := tuple_args_publishable sig_known rfl hm1 (by simp) σ.nr (by simp)
  have hsrc := tuple_args_publishable sig_known rfl hm1 (by simp) σ.src (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_m2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | exact hn σ.ni rfl
      | exact ⟨fun ni nr hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact ⟨hn _ rfl, hnr⟩,
          fun h => absurd h (pub_ne (by decide))⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hI' := lift3 hle hI
  have hm2 : ⟪pub "2", pk(σ.ltkI), σ.pkR, σ.ni, σ.nr, σ.src⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hI'.1, Bytes.Publishable.mono_fast _ _ _ hle hpR,
      Bytes.Publishable.mono_fast _ _ _ hle (hn σ.ni rfl), Bytes.Publishable.mono_fast _ _ _ hle hnr,
      Bytes.Publishable.mono_fast _ _ _ hle hsrc⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_m2, List.mem_singleton] at hc
    subst hc
    exact ⟨hI', Bytes.Publishable.mono_fast _ _ _ hle hpR, fun ni hx => (pub_ne_pair hx).elim,
      S_pub (Bytes.Publishable.mono_fast _ _ _ hle hic)⟩
  · intro o ho
    simp only [I_m2, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm2, ?_⟩
    rw [hsign]
    refine sign_publishable hm2.1 hI'.1 (.inl fun pkI pkR ni nr src hm => ?_)
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact ⟨j, hj _ (by simp [I_m2])⟩⟩

theorem idetect_ok : RuleInv I_detect (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkI σ.pkR ⟪pub "m2", σ.ni⟫ σ.ic))) (by simp [I_detect])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr,
    σ.src⟫, σ.sig⟫)) (by simp [I_detect])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkI tr ∧ σ.pkR.Publishable tr ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ σ.ic.Publishable tr := h1
  obtain ⟨hI, hpR, hn, hic⟩ := h1
  have hm1 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr, σ.src⟫ (by simp)
  have hnr := tuple_args_publishable sig_known rfl hm1 (by simp) σ.nr (by simp)
  have hsrc := tuple_args_publishable sig_known rfl hm1 (by simp) σ.src (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | exact hn σ.ni rfl
      | exact ⟨fun ni nr hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact ⟨hn _ rfl, hnr⟩,
          fun h => absurd h (pub_ne (by decide))⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hI' := lift3 hle hI
  have hm2 : ⟪pub "2", pk(σ.ltkI), σ.pkR, σ.ni, σ.nr, σ.src⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hI'.1, Bytes.Publishable.mono_fast _ _ _ hle hpR,
      Bytes.Publishable.mono_fast _ _ _ hle (hn σ.ni rfl), Bytes.Publishable.mono_fast _ _ _ hle hnr,
      Bytes.Publishable.mono_fast _ _ _ hle hsrc⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_detect, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [I_detect, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm2, ?_⟩
    rw [hsign]
    refine sign_publishable hm2.1 hI'.1 (.inl fun pkI pkR ni nr src hm => ?_)
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact ⟨j, hj _ (by simp [I_detect])⟩⟩

theorem rm2_ok : RuleInv R_m2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_R σ.id σ.ltkR σ.pkI ⟪pub "m2", σ.ni, σ.nr⟫ σ.src)))
    (by simp [R_m2])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "2", σ.pkI, pk(σ.ltkR), σ.ni, σ.nr,
    σ.src⟫, σ.sig⟫)) (by simp [R_m2])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkR tr ∧ (∃ kI, σ.pkI = pk(kI) ∧ agentKey kI tr) ∧
      (∀ ni nr, ⟪pub "m2", σ.ni, σ.nr⟫ = ⟪pub "m2", ni, nr⟫ → ni.Publishable tr ∧
        nr.Publishable tr) ∧ σ.src.Publishable tr := h1
  obtain ⟨hR, ⟨kI, hkI, hI⟩, hnn, hsrc⟩ := h1
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [R_m2]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_m2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun ni nr hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact hnn _ _ rfl, ?_⟩
    intro _ heq
    have e1 := heq verify(σ.sig, ⟪pub "2", σ.pkI, pk(σ.ltkR), σ.ni, σ.nr, σ.src⟫,
      σ.pkI) true() (by simp [R_m2])
    obtain ⟨k, hs, hp⟩ := verify_true e1
    rw [hkI] at hp
    obtain rfl := pk_inj hp
    rw [hs, hsign] at hsg
    rcases sign_inv hsg with hsp | hkp
    · exact .inl (hsp _ _ _ _ _ (by rw [hkI]))
    · right
      have hc := corrupt_of_canFlow hkp.2
      rw [hI.2.1] at hc
      obtain ⟨j, hj⟩ := hc
      exact ⟨_, j, hj⟩
  intro c hc
  simp only [R_m2, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 hle hR, ⟨kI, hkI, lift3 hle hI⟩, fun ni nr hx => (pub_ne_pair hx).elim,
    Bytes.Publishable.mono_fast _ _ _ hle hsrc⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, compromise_ok.toF⟩
  · exact ⟨_, bindInit_ok.toF⟩
  · exact ⟨_, bindResp_ok.toF⟩
  · exact ⟨_, im0_ok⟩
  · exact ⟨_, rm1_ok⟩
  · exact ⟨_, im2_ok.toF⟩
  · exact ⟨_, idetect_ok.toF⟩
  · exact ⟨_, rm2_ok.toF⟩

/-! ## The lemma -/

/-- **`correct_dolevyao`**, proven with Bob DyLean's methodology: without compromised keys, the
    initiator's signature on `m2` is honest, so the initiator logged the same session before. -/
theorem correct_dolevyao_proof : correct_dolevyao := by
  intro tr h _ hres pks nonces c t1 ⟨hs, hnc⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, -, hR⟩ := act_inv hinv hs
  rcases hR rfl (fun x y hm => hres.1 x y t1 ⟨ri, hri, hm⟩) with ⟨j, hj⟩ | ⟨k, j, hj⟩
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hjt, hj⟩ := actionAt_prefix hj
    exact ⟨j, hjt, hj⟩
  · rw [Trace.erase_prefix] at hj
    exact absurd ⟨k, j, (actionAt_prefix hj).2⟩ hnc

/-- A value publishable at `i` whose `Gen` is logged at `j`: `j < i`. Its label is corrupt at `i`,
    so `Gen` was logged before `i`, and a nonce has one `Gen` (its timestamp). -/
theorem gen_before {trP : ProofTrace} (hinv : trP.Invariant) {x : Bytes} {i j : Nat}
    (hp : x.Publishable (trP.prefix i)) (hg : ActionAt trP.erase j (LAction.user (Action.Gen x))) : j < i := by
  obtain ⟨rj, hrj, -, hxj, hlj, hij, hlabj⟩ := act_inv hinv hg
  have hc := corrupt_of_canFlow hp.2
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hp.1),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hij), hlabj] at hc
  obtain ⟨k, hk⟩ := hc
  rw [Trace.erase_prefix] at hk
  obtain ⟨hki, hk⟩ := actionAt_prefix hk
  obtain ⟨rk, hrk, -, hxk, hlk, -, -⟩ := act_inv hinv hk
  have hjl := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
  have hkl := Trace.lt_length_of_eventLoggedAt _ _ _ hrk
  rw [Trace.length_erase] at hjl hkl
  rw [hxj] at hxk
  have hjk := freshAt_inj hxk
  simp only [Trace.length_prefix] at hjk hlj hlk
  have : min trP.length j = j := by omega
  have : min trP.length k = k := by omega
  omega

/-- **`force_nonce_ordering`**, proven with Bob DyLean's methodology: the nonces of a session and
    the first nonce of `Nonces` are publishable when logged, so their `Gen` came before
    (`gen_before`). -/
theorem force_nonce_ordering_proof : force_nonce_ordering := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  refine ⟨fun role pks ni nr c i j ⟨hs, hg⟩ => ?_, fun role pks ni nr c i j ⟨hs, hg⟩ => ?_,
    fun id ni nr i j ⟨hn, hg⟩ => ?_⟩
  · obtain ⟨_, _, _, hd, -⟩ := act_inv hinv hs
    exact gen_before hinv (hd ni nr rfl).1 hg
  · obtain ⟨_, _, _, hd, -⟩ := act_inv hinv hs
    exact gen_before hinv (hd ni nr rfl).2 hg
  · obtain ⟨_, _, _, hp⟩ := act_inv hinv hn
    exact gen_before hinv hp hg

end counter_example
