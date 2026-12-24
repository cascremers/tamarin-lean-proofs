/-
  Design document §16 (D70): `detect_sound` of `examples/csf17/counter-protocol.spthy`, combining
  Bob DyLean's labels with the origin lemmas and `Linear`, without hypotheses.

  Labels: an agent key `k` is corrupt once `Compromise(pk(k))` is logged. The signature predicate
  says that a signed `<'2', pkI, pkR, ni, nr, src>` is the initiator's (`Session('I', …)` was
  logged) and a signed `<'1', pkR, pkI, ni, nr, src>` the responder's (`Nonces(id, ni, nr)` and
  `Begin('R', <pkI, pkR>, src)` were logged by one step). So a responder's session names an
  initiator's session or a compromise of the initiator's key, and an initiator's session names the
  responder's `R_m1` step or a compromise of the responder's key.

  Entries: the initiator and the responder of a key pair each have one state chain
  (`pairings_unique`), and their counters are `S^n('0')`. With neither key compromised before the
  detection at `t1`, the responder's step `R_m1` that the initiator's check names consumed the
  counter `S^b('0')`, the initiator's state the counter `S^a('0')`, and `a = b`: each completed
  responder round goes back to an initiator round with the same counter (`b ≤ a`), and the
  initiator's last completed round to a responder step `R_m1` earlier in the same chain (`a ≤ b`).
  Then `src = S(ic)`, against `InEq(S(ic), src)`.
-/
import Distribution.examples.csf17.counter_protocol.LaterMisuseTheory
import TamarinDyLean.ProtocolProofs.TraceInvU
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

/-- The responder sent `<'1', pkR, pkI, ni, nr, src>` (its step `R_m1`). -/
def respSigned (m : Bytes) (tr : ExecTrace) : Prop :=
  ∀ pkR pkI ni nr src, m = ⟪pub "1", pkR, pkI, ni, nr, src⟫ →
    ∃ j id, ActionAt tr j (LAction.user (Action.Nonces id ni nr)) ∧
      ActionAt tr j (LAction.user (Action.Begin (pub "R") ⟪pkI, pkR⟫ src))

theorem respSigned_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : respSigned m tr1) :
    respSigned m tr2 := by
  intro pkR pkI ni nr src hm
  obtain ⟨j, id, h1, h2⟩ := h pkR pkI ni nr src hm
  exact ⟨j, id, actionAt_later hle h1, actionAt_later hle h2⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := initSigned m tr.erase ∧ respSigned m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact ⟨initSigned_later (Trace.erase.mono tr1 tr2 hle) h.1, respSigned_later (Trace.erase.mono tr1 tr2 hle) h.2⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of an agent key `x`: corrupt once `Compromise(pk(x))` is logged. -/
def compLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Compromise pk(x)))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- An agent key. -/
def agentKey (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = compLabel k ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_AgentKey k => agentKey k tr
    | .St_I _ ltkI pkR x ic => agentKey ltkI tr ∧ (∃ kR, pkR = pk(kR) ∧ agentKey kR tr) ∧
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
      | (obtain ⟨h1, ⟨kR, hkR, h2⟩, h3, h4⟩ := h
         exact ⟨lift3 hle h1, ⟨kR, hkR, lift3 hle h2⟩,
           fun ni hx => Bytes.Publishable.mono_fast _ _ _ hle (h3 ni hx), Bytes.Publishable.mono_fast _ _ _ hle h4⟩)
      | (obtain ⟨h1, ⟨kI, hkI, h2⟩, h3, h4⟩ := h
         exact ⟨lift3 hle h1, ⟨kI, hkI, lift3 hle h2⟩, fun ni nr hx => (h3 ni nr hx).imp
           (Bytes.Publishable.mono_fast _ _ _ hle) (Bytes.Publishable.mono_fast _ _ _ hle),
           Bytes.Publishable.mono_fast _ _ _ hle h4⟩)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Nonces _ ni _ => ni.Publishable tr
    | .Session r k d c => (∀ ni nr, d = ⟪ni, nr⟫ → ni.Publishable tr ∧ nr.Publishable tr) ∧
        (r = pub "R" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
          (∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "I") k d c))) ∨
          ∃ pkI pkR j, k = ⟪pkI, pkR⟫ ∧ ActionAt tr.erase j (LAction.user (Action.Compromise pkI))) ∧
        (r = pub "I" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) → ∀ ni nr, d = ⟪ni, nr⟫ →
          (∃ j id, ActionAt tr.erase j (LAction.user (Action.Nonces id ni nr)) ∧
            ActionAt tr.erase j (LAction.user (Action.Begin (pub "R") k c))) ∨
          ∃ pkI pkR j, k = ⟪pkI, pkR⟫ ∧ ActionAt tr.erase j (LAction.user (Action.Compromise pkR)))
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

theorem pkKey_later {p : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : ∃ k, p = pk(k) ∧ agentKey k tr1) : ∃ k, p = pk(k) ∧ agentKey k tr2 :=
  let ⟨k, hk, ha⟩ := h; ⟨k, hk, lift3 hle ha⟩

theorem pkKey_pub {p : Bytes} {tr : ProofTrace} (h : ∃ k, p = pk(k) ∧ agentKey k tr) : p.Publishable tr := by
  obtain ⟨k, rfl, ha⟩ := h; exact pk_pub ha.1

/-- The initiator's check of the responder's signature on `m1`: the responder's step `R_m1`
    logged `Nonces` and `Begin`, unless the responder's key is compromised. -/
theorem session_I_ok {tr : ProofTrace} {ltkI pkR ni nr src sg : Bytes} (hsg : sg.Publishable tr)
    (hpR : ∃ kR, pkR = pk(kR) ∧ agentKey kR tr)
    (e1 : verify(sg, ⟪pub "1", pkR, pk(ltkI), ni, nr, src⟫, pkR) = true()) :
    (∃ j id, ActionAt tr.erase j (LAction.user (Action.Nonces id ni nr)) ∧
      ActionAt tr.erase j (LAction.user (Action.Begin (pub "R") ⟪pk(ltkI), pkR⟫ src))) ∨
    ∃ pkI pkR' j, ⟪pk(ltkI), pkR⟫ = ⟪pkI, pkR'⟫ ∧
      ActionAt tr.erase j (LAction.user (Action.Compromise pkR')) := by
  obtain ⟨kR, hkR, hR⟩ := hpR
  obtain ⟨k, hs, hp⟩ := verify_true e1
  rw [hkR] at hp
  obtain rfl := pk_inj hp
  rw [hs, hsign] at hsg
  rcases sign_inv hsg with hsp | hkp
  · exact .inl (hsp.2 _ _ _ _ _ rfl)
  · right
    have hc := corrupt_of_canFlow hkp.2
    rw [hR.2.1] at hc
    obtain ⟨j, hj⟩ := hc
    exact ⟨_, _, j, rfl, by rw [hkR]; exact hj⟩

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
  exact ⟨lift3 hle ha, ⟨σ.ltkB, rfl, lift3 hle hb⟩, fun ni hx => (pub_ne_pair hx).elim, pub_publishable _ _⟩⟩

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

theorem im0_ok : RuleInvF I_m0 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkI σ.pkR (pub "m0") σ.ic))) (by simp [I_m0])
  simp only [Prem.fact, stateInv_user] at h
  have h : agentKey σ.ltkI tr ∧ (∃ kR, σ.pkR = pk(kR) ∧ agentKey kR tr) ∧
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
    all_goals trivial
  have h0 := lift3 hle hf0
  have hni : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_m0, List.mem_singleton] at hc
    subst hc
    refine ⟨lift3 hle hI, pkKey_later hle hpR, fun ni hx => ?_,
      Bytes.Publishable.mono_fast _ _ _ hle hic⟩
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and] at this
    rw [← this]
    exact hni
  · intro o ho
    simp only [I_m0, List.mem_singleton] at ho
    subst ho
    exact hni⟩

theorem rm1_ok : RuleInvF R_m1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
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
    all_goals trivial
  have h0 := lift3 hle hf0
  have hnr : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
  have hj : ∀ a ∈ R_m1.actions σ fr, ActionAt tr'.erase tr.length (LAction.user a) :=
    fun a ha => actionAt_of_loggedAt hlog ha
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
    refine sign_publishable hm1.1 hR'.1 (.inl ⟨fun pkI pkR ni nr src hm => absurd (tuple_head hm) (pub_ne (by decide)),
      fun pkR pkI ni nr src hm => ?_⟩)
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact ⟨tr.length, σ.id, hj _ (by simp [R_m1] <;> rfl), hj _ (by simp [R_m1] <;> rfl)⟩⟩

theorem im2_ok : RuleInv I_m2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkI σ.pkR ⟪pub "m2", σ.ni⟫ σ.ic))) (by simp [I_m2])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr,
    σ.src⟫, σ.sig⟫)) (by simp [I_m2])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkI tr ∧ (∃ kR, σ.pkR = pk(kR) ∧ agentKey kR tr) ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ σ.ic.Publishable tr := h1
  obtain ⟨hI, hpR, hn, hic⟩ := h1
  have hm1 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr, σ.src⟫ (by simp)
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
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
          fun h => absurd h (pub_ne (by decide)), fun _ heq ni nr hd => by
            obtain ⟨rfl, rfl⟩ := pair_inj' hd
            exact session_I_ok hsg hpR (heq _ _ (by simp [I_m2]))⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hI' := lift3 hle hI
  have hm2 : ⟪pub "2", pk(σ.ltkI), σ.pkR, σ.ni, σ.nr, σ.src⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hI'.1, pkKey_pub (pkKey_later hle hpR),
      Bytes.Publishable.mono_fast _ _ _ hle (hn σ.ni rfl), Bytes.Publishable.mono_fast _ _ _ hle hnr,
      Bytes.Publishable.mono_fast _ _ _ hle hsrc⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_m2, List.mem_singleton] at hc
    subst hc
    exact ⟨hI', pkKey_later hle hpR, fun ni hx => (pub_ne_pair hx).elim,
      S_pub (Bytes.Publishable.mono_fast _ _ _ hle hic)⟩
  · intro o ho
    simp only [I_m2, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm2, ?_⟩
    rw [hsign]
    refine sign_publishable hm2.1 hI'.1 (.inl ⟨fun pkI pkR ni nr src hm => ?_,
      fun pkR pkI ni nr src hm => absurd (tuple_head hm) (pub_ne (by decide))⟩)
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
  have h1 : agentKey σ.ltkI tr ∧ (∃ kR, σ.pkR = pk(kR) ∧ agentKey kR tr) ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ σ.ic.Publishable tr := h1
  obtain ⟨hI, hpR, hn, hic⟩ := h1
  have hm1 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "1", σ.pkR, pk(σ.ltkI), σ.ni, σ.nr, σ.src⟫ (by simp)
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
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
          fun h => absurd h (pub_ne (by decide)), fun _ heq ni nr hd => by
            obtain ⟨rfl, rfl⟩ := pair_inj' hd
            exact session_I_ok hsg hpR (heq _ _ (by simp [I_detect]))⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hI' := lift3 hle hI
  have hm2 : ⟪pub "2", pk(σ.ltkI), σ.pkR, σ.ni, σ.nr, σ.src⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hI'.1, pkKey_pub (pkKey_later hle hpR),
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
    refine sign_publishable hm2.1 hI'.1 (.inl ⟨fun pkI pkR ni nr src hm => ?_,
      fun pkR pkI ni nr src hm => absurd (tuple_head hm) (pub_ne (by decide))⟩)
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
    refine ⟨fun ni nr hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact hnn _ _ rfl, ?_,
      fun h => absurd h (pub_ne (by decide))⟩
    intro _ heq
    have e1 := heq verify(σ.sig, ⟪pub "2", σ.pkI, pk(σ.ltkR), σ.ni, σ.nr, σ.src⟫,
      σ.pkI) true() (by simp [R_m2])
    obtain ⟨k, hs, hp⟩ := verify_true e1
    rw [hkI] at hp
    obtain rfl := pk_inj hp
    rw [hs, hsign] at hsg
    rcases sign_inv hsg with hsp | hkp
    · exact .inl (hsp.1 _ _ _ _ _ (by rw [hkI]))
    · right
      have hc := corrupt_of_canFlow hkp.2
      rw [hI.2.1] at hc
      obtain ⟨j, hj⟩ := hc
      exact ⟨σ.pkI, pk(σ.ltkR), j, rfl, by rw [hkI]; exact hj⟩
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

/-! ## The state chains (origin lemmas and `Linear`) -/

theorem S_inj {a b : Bytes} (h : S(a) = S(b)) : a = b := by
  rw [hS, hS] at h; simpa using (node_inj h).2

theorem pub_ne_S {s : String} {x : Bytes} (h : pub s = S(x)) : False := by
  rw [hS] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-- The counter `S^n('0')`. -/
def Sn : Nat → Bytes
  | 0 => pub "0"
  | n + 1 => S(Sn n)

theorem Sn_inj : ∀ {n m : Nat}, Sn n = Sn m → n = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (pub_ne_S h).elim
  | _ + 1, 0, h => (pub_ne_S h.symm).elim
  | _ + 1, _ + 1, h => congrArg (· + 1) (Sn_inj (S_inj h))

theorem pub_ne_triple {s : String} {a b c : Bytes} (h : pub s = ⟪a, b, c⟫) : False :=
  pub_ne_pair (by simpa only [tuple] using h)

section

variable {es : List (Entry Fact Action)}

theorem same_consumer (hl : LinearE es) {e1 e2 u : Nat} {r1 r2 : RuleInstance Action}
    (he1 : es[e1]? = some (.ev r1)) (he2 : es[e2]? = some (.ev r2)) (h1 : u ∈ r1.linear) (h2 : u ∈ r2.linear) :
    e1 = e2 := by
  obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 h2
  exact (hl _ _ _ _ _ _ _ he1 he2 hk1 hk2).1

theorem prem_first {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hst : StepAt rules es pre r σ hs) {p0 : Prem Fact} {rest : List (Prem Fact)}
    (hp : r.prems σ (freshVec pre.length r.nFresh) = p0 :: rest) (h0 : p0.isLinear = true) :
    ∃ u, u ∈ (r.instAt σ hs pre.length).linear ∧ u < pre.length ∧ es[u]? = some (.st p0.fact) := by
  have hln : hs.length = (r.prems σ (freshVec pre.length r.nFresh)).length := hst.checks.1
  rw [hp] at hln
  match hs, hln with
  | u0 :: hs', _ =>
    obtain ⟨hlt, hf⟩ := hst.prem (p0, u0) (by rw [hp]; simp)
    refine ⟨u0, ?_, hlt, hf⟩
    simp [Rule.instAt, mkInstance, hp, h0]

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

theorem fv0 {n : Nat} (b : Nat) (h : 0 < n) : (freshVec b n)[0] = freshValue b 32 := by
  rw [freshVec_get _ _ 0 h]; rfl

/-- How a stored initiator state was made (keys kept along the chain). -/
theorem stI_prod2 (hes : ReachableE rules es) {s : Nat} {id a b ph c : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.St_I id a b ph c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ s = pre.length + 2 ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) ∧ ph = pub "m0" ∧ c = pub "0") ∨
    (∃ e u ri ph0 c0, es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧ u < e ∧ s = e + 1 ∧
      es[u]? = some (.st (.user (Fact.St_I id a b ph0 c0))) ∧
      ((ph0 = pub "m0" ∧ c = c0 ∧ ∃ p, e = p + 1 ∧ ph = ⟪pub "m2", freshValue p 32⟫) ∨
       (∃ ni nr src, ph0 = ⟪pub "m2", ni⟫ ∧ ph = pub "m0" ∧ c = S(c0) ∧
         ActionAt (build es) e (LAction.user (Action.Session (pub "I") ⟪pk(a), b⟫
           ⟪ni, nr⟫ src)) ∧
         ActionAt (build es) e (LAction.user (Action.Eq S(c0) src))))) := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      exact .inl ⟨pre, σ, hs', hstep, rfl, h1.symm.trans (fv0 _ (by decide)), h2.symm, h3.symm, h4.symm, h5.symm⟩
  · simp only [I_m0, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3, h5] at hfu
      refine .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [I_m0]; omega, rfl, hfu, .inl ⟨rfl, rfl, pre.length, rfl, ?_⟩⟩
      (rw [← h4]; try dsimp only [I_m0.ni]; rw [freshVec_get _ _ 0 (by decide)])
      try rfl
  · simp only [I_m2, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [I_m2]; omega, rfl, hfu,
        .inr ⟨σ.ni, σ.nr, σ.src, rfl, h4.symm, h5.symm, ?_, ?_⟩⟩
      · rw [← h2, ← h3]; exact act_of_step hstep (by simp [I_m2])
      · exact act_of_step hstep (by simp [I_m2])

/-- How a stored responder state was made (keys kept along the chain). -/
theorem stR_prod2 (hes : ReachableE rules es) {s : Nat} {id a b ph c : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.St_R id a b ph c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_Resp σ hs ∧ s = pre.length + 2 ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) ∧ ph = pub "m1" ∧ c = pub "0") ∨
    (∃ e u ri ph0 c0, es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧ u < e ∧ s = e + 1 ∧
      es[u]? = some (.st (.user (Fact.St_R id a b ph0 c0))) ∧
      ((ph0 = pub "m1" ∧ c = S(c0) ∧ ∃ ni nr, ph = ⟪pub "m2", ni, nr⟫) ∨
       (∃ ni nr, ph0 = ⟪pub "m2", ni, nr⟫ ∧ ph = pub "m1" ∧ c = c0 ∧
         ActionAt (build es) e (LAction.user (Action.Session (pub "R") ⟪b, pk(a)⟫
           ⟪ni, nr⟫ c0))))) := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Resp, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      exact .inl ⟨pre, σ, hs', hstep, rfl, h1.symm.trans (fv0 _ (by decide)), h2.symm, h3.symm, h4.symm, h5.symm⟩
  · simp only [R_m1, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      exact .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [R_m1]; omega, rfl, hfu,
        .inl ⟨rfl, h5.symm, _, _, h4.symm⟩⟩
  · simp only [R_m2, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3, h5] at hfu
      refine .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [R_m2]; omega, rfl, hfu,
        .inr ⟨σ.ni, σ.nr, rfl, h4.symm, rfl, ?_⟩⟩
      rw [← h2, ← h3, ← h5]; exact act_of_step hstep (by simp [R_m2])

theorem stI_cnt (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_I id a b ph c))) → ∃ n, c = Sn n := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stI_prod2 hes hs with ⟨-, -, -, -, -, -, -, -, -, hc⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, hk⟩
  · exact ⟨0, hc⟩
  · obtain ⟨n, hn⟩ := ih u (by omega) hfu
    rcases hk with ⟨-, hc, -⟩ | ⟨-, -, -, -, -, hc, -, -⟩
    · exact ⟨n, hc.trans hn⟩
    · exact ⟨n + 1, by rw [hc, hn]; rfl⟩

theorem stR_cnt (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_R id a b ph c))) → ∃ n, c = Sn n := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stR_prod2 hes hs with ⟨-, -, -, -, -, -, -, -, -, hc⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, hk⟩
  · exact ⟨0, hc⟩
  · obtain ⟨n, hn⟩ := ih u (by omega) hfu
    rcases hk with ⟨-, hc, -⟩ | ⟨-, -, -, -, hc, -⟩
    · exact ⟨n + 1, by rw [hc, hn]; rfl⟩
    · exact ⟨n, hc.trans hn⟩

theorem rootI (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_I id a b ph c))) →
    ∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ pre.length + 2 ≤ s ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stI_prod2 hes hs with ⟨pre, σ, hs', hst, rfl, h1, h2, h3, -, -⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, -⟩
  · exact ⟨pre, σ, hs', hst, Nat.le_refl _, h1, h2, h3⟩
  · obtain ⟨pre, σ, hs', hst, hle, h1, h2, h3⟩ := ih u (by omega) hfu
    exact ⟨pre, σ, hs', hst, by omega, h1, h2, h3⟩

theorem rootR (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_R id a b ph c))) →
    ∃ pre σ hs, StepAt rules es pre BindState_Resp σ hs ∧ pre.length + 2 ≤ s ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stR_prod2 hes hs with ⟨pre, σ, hs', hst, rfl, h1, h2, h3, -, -⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, -⟩
  · exact ⟨pre, σ, hs', hst, Nat.le_refl _, h1, h2, h3⟩
  · obtain ⟨pre, σ, hs', hst, hle, h1, h2, h3⟩ := ih u (by omega) hfu
    exact ⟨pre, σ, hs', hst, by omega, h1, h2, h3⟩

theorem no_overlapI (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_I id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_I id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ t1 ∈ ri.linear ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stI_prod2 hes ht2 with ⟨pre, σ, hs, hst, rfl, hid, -, -, -, -⟩ | ⟨e, u, ri, ph0, c0, he, hu, hue, rfl, hfu, -⟩
  · obtain ⟨pre', σ', hs', hst', hle, hid', -, -⟩ := rootI hes t1 ht1
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hfu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hfu ht1
      have := same_consumer hl hc he huc hu
      omega

theorem no_overlapR (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_R id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_R id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ t1 ∈ ri.linear ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stR_prod2 hes ht2 with ⟨pre, σ, hs, hst, rfl, hid, -, -, -, -⟩ | ⟨e, u, ri, ph0, c0, he, hu, hue, rfl, hfu, -⟩
  · obtain ⟨pre', σ', hs', hst', hle, hid', -, -⟩ := rootR hes t1 ht1
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · rcases Nat.lt_trichotomy t1 u with h1u | rfl | hu1
    · obtain ⟨c, rc, hc, h1c, hcu⟩ := ih u (by omega) h1u ht1 hfu
      exact ⟨c, rc, hc, h1c, by omega⟩
    · exact ⟨e, ri, he, hu, by omega⟩
    · obtain ⟨c, rc, hc, huc, hc1⟩ := ih t1 (by omega) hu1 hfu ht1
      have := same_consumer hl hc he huc hu
      omega

/-- A state of a session consumed after the step `e1` (which consumes a state of the session) was
    stored after `e1`. -/
theorem afterI (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 u1 u2 : Nat} {r1 r2 : RuleInstance Action}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}
    (he1 : es[e1]? = some (.ev r1)) (hu1 : u1 ∈ r1.linear) (hu1e : u1 < e1)
    (hf1 : es[u1]? = some (.st (.user (Fact.St_I id a1 b1 p1 c1))))
    (he2 : es[e2]? = some (.ev r2)) (hu2 : u2 ∈ r2.linear)
    (hf2 : es[u2]? = some (.st (.user (Fact.St_I id a2 b2 p2 c2)))) (h12 : e1 < e2) : e1 < u2 := by
  rcases Nat.lt_trichotomy u2 u1 with h | h | h
  · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapI hes hl u1 h hf2 hf1
    have := same_consumer hl hc he2 huc hu2
    omega
  · subst h
    have := same_consumer hl he1 he2 hu1 hu2
    omega
  · rcases Nat.lt_or_ge e1 u2 with h' | h'
    · exact h'
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapI hes hl u2 h hf1 hf2
      have := same_consumer hl hc he1 huc hu1
      omega

theorem afterR (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 u1 u2 : Nat} {r1 r2 : RuleInstance Action}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}
    (he1 : es[e1]? = some (.ev r1)) (hu1 : u1 ∈ r1.linear) (hu1e : u1 < e1)
    (hf1 : es[u1]? = some (.st (.user (Fact.St_R id a1 b1 p1 c1))))
    (he2 : es[e2]? = some (.ev r2)) (hu2 : u2 ∈ r2.linear)
    (hf2 : es[u2]? = some (.st (.user (Fact.St_R id a2 b2 p2 c2)))) (h12 : e1 < e2) : e1 < u2 := by
  rcases Nat.lt_trichotomy u2 u1 with h | h | h
  · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapR hes hl u1 h hf2 hf1
    have := same_consumer hl hc he2 huc hu2
    omega
  · subst h
    have := same_consumer hl he1 he2 hu1 hu2
    omega
  · rcases Nat.lt_or_ge e1 u2 with h' | h'
    · exact h'
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapR hes hl u2 h hf1 hf2
      have := same_consumer hl hc he1 huc hu1
      omega

/-- **The initiator's counter never decreases**: a later state of the session than the step `x`
    has a counter at least that of the state `x` stores (which is an initiator state). -/
theorem I_after (hes : ReachableE rules es) (hl : LinearE es) : ∀ s : Nat, ∀ {x ux : Nat} {rx : RuleInstance Action}
    {id a0 b0 p0 c0 a b ph c : Bytes}, es[x]? = some (.ev rx) → ux ∈ rx.linear → ux < x →
    es[ux]? = some (.st (.user (Fact.St_I id a0 b0 p0 c0))) → x < s →
    es[s]? = some (.st (.user (Fact.St_I id a b ph c))) →
    ∃ a1 b1 p1 n m, es[x + 1]? = some (.st (.user (Fact.St_I id a1 b1 p1 (Sn n)))) ∧ c = Sn m ∧ n ≤ m := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro x ux rx id a0 b0 p0 c0 a b ph c hx hux huxx hfx hxs hs
  rcases stI_prod2 hes hs with ⟨pre, σ, hs', hst, hsp, hid, -, -, -, -⟩ | ⟨e, u, ri, ph1, c1, he, hu, hue, hse, hfu, hk⟩
  · obtain ⟨pre', σ', hs'', hst', hle', hid', -, -⟩ := rootI hes ux hfx
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · obtain ⟨m, hm⟩ := stI_cnt hes s hs
    rcases Nat.lt_trichotomy u ux with h | h | h
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapI hes hl ux h hfu hfx
      have := same_consumer hl hc he huc hu
      omega
    · subst h
      have := same_consumer hl he hx hu hux
      refine ⟨a, b, ph, m, m, ?_, hm, Nat.le_refl _⟩
      rw [show x + 1 = s by omega, ← hm]; exact hs
    · rcases Nat.lt_or_ge x u with hxu | hxu
      · obtain ⟨a1, b1, p1, n, m', h1, hm', hnm⟩ := ih u (by omega) hx hux huxx hfx hxu hfu
        refine ⟨a1, b1, p1, n, m, h1, hm, ?_⟩
        rcases hk with ⟨-, hcc, -⟩ | ⟨-, -, -, -, -, hcc, -, -⟩
        · rw [hcc, hm'] at hm; have := Sn_inj hm; omega
        · rw [hcc, hm'] at hm; have := Sn_inj (show Sn (m' + 1) = Sn m from hm); omega
      · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapI hes hl u h hfx hfu
        have := same_consumer hl hc hx huc hux
        omega

/-- **The responder's counter never decreases** (as `I_after`). -/
theorem R_after (hes : ReachableE rules es) (hl : LinearE es) : ∀ s : Nat, ∀ {x ux : Nat} {rx : RuleInstance Action}
    {id a0 b0 p0 c0 a b ph c : Bytes}, es[x]? = some (.ev rx) → ux ∈ rx.linear → ux < x →
    es[ux]? = some (.st (.user (Fact.St_R id a0 b0 p0 c0))) → x < s →
    es[s]? = some (.st (.user (Fact.St_R id a b ph c))) →
    ∃ a1 b1 p1 n m, es[x + 1]? = some (.st (.user (Fact.St_R id a1 b1 p1 (Sn n)))) ∧ c = Sn m ∧ n ≤ m := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro x ux rx id a0 b0 p0 c0 a b ph c hx hux huxx hfx hxs hs
  rcases stR_prod2 hes hs with ⟨pre, σ, hs', hst, hsp, hid, -, -, -, -⟩ | ⟨e, u, ri, ph1, c1, he, hu, hue, hse, hfu, hk⟩
  · obtain ⟨pre', σ', hs'', hst', hle', hid', -, -⟩ := rootR hes ux hfx
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · obtain ⟨m, hm⟩ := stR_cnt hes s hs
    rcases Nat.lt_trichotomy u ux with h | h | h
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapR hes hl ux h hfu hfx
      have := same_consumer hl hc he huc hu
      omega
    · subst h
      have := same_consumer hl he hx hu hux
      refine ⟨a, b, ph, m, m, ?_, hm, Nat.le_refl _⟩
      rw [show x + 1 = s by omega, ← hm]; exact hs
    · rcases Nat.lt_or_ge x u with hxu | hxu
      · obtain ⟨a1, b1, p1, n, m', h1, hm', hnm⟩ := ih u (by omega) hx hux huxx hfx hxu hfu
        refine ⟨a1, b1, p1, n, m, h1, hm, ?_⟩
        rcases hk with ⟨-, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
        · rw [hcc, hm'] at hm; have := Sn_inj (show Sn (m' + 1) = Sn m from hm); omega
        · rw [hcc, hm'] at hm; have := Sn_inj hm; omega
      · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapR hes hl u h hfx hfu
        have := same_consumer hl hc hx huc hux
        omega

/-- Initiator states with the same keys belong to one session (`pairings_unique`). -/
theorem same_idI (hes : ReachableE rules es)
    (hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j)
    {u0 u2 : Nat} {id0 id2 a b p0 c0 p2 c2 : Bytes}
    (h0 : es[u0]? = some (.st (.user (Fact.St_I id0 a b p0 c0))))
    (h2 : es[u2]? = some (.st (.user (Fact.St_I id2 a b p2 c2)))) : id0 = id2 := by
  obtain ⟨q0, σ0, hs0, hst0, -, hid0, ha0, hb0⟩ := rootI hes u0 h0
  obtain ⟨q2, σ2, hs2, hst2, -, hid2, ha2, hb2⟩ := rootI hes u2 h2
  have hk : σ0.ltkB = σ2.ltkB := pk_inj (hb0.symm.trans hb2)
  have hP0 := act_of_step hst0 (a := Action.Paired (freshVec q0.length BindState_Init.nFresh)[0] (pub "I") σ0.ltkA σ0.ltkB)
    (by simp [BindState_Init])
  have hP2 := act_of_step hst2 (a := Action.Paired (freshVec q2.length BindState_Init.nFresh)[0] (pub "I") σ2.ltkA σ2.ltkB)
    (by simp [BindState_Init])
  rw [← ha2, ha0, ← hk] at hP2
  have := hpu _ _ _ _ _ _ _ ⟨hP0, hP2⟩
  have hq : q0.length = q2.length := by simp only [BindState_Init] at this; omega
  rw [hid0, hid2, hq]

/-- Responder states with the same keys belong to one session (`pairings_unique`). -/
theorem same_idR (hes : ReachableE rules es)
    (hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j)
    {u0 u2 : Nat} {id0 id2 a b p0 c0 p2 c2 : Bytes}
    (h0 : es[u0]? = some (.st (.user (Fact.St_R id0 a b p0 c0))))
    (h2 : es[u2]? = some (.st (.user (Fact.St_R id2 a b p2 c2)))) : id0 = id2 := by
  obtain ⟨q0, σ0, hs0, hst0, -, hid0, ha0, hb0⟩ := rootR hes u0 h0
  obtain ⟨q2, σ2, hs2, hst2, -, hid2, ha2, hb2⟩ := rootR hes u2 h2
  have hk : σ0.ltkB = σ2.ltkB := pk_inj (hb0.symm.trans hb2)
  have hP0 := act_of_step hst0 (a := Action.Paired (freshVec q0.length BindState_Resp.nFresh)[0] (pub "R") σ0.ltkA σ0.ltkB)
    (by simp [BindState_Resp])
  have hP2 := act_of_step hst2 (a := Action.Paired (freshVec q2.length BindState_Resp.nFresh)[0] (pub "R") σ2.ltkA σ2.ltkB)
    (by simp [BindState_Resp])
  rw [← ha2, ha0, ← hk] at hP2
  have := hpu _ _ _ _ _ _ _ ⟨hP0, hP2⟩
  have hq : q0.length = q2.length := by simp only [BindState_Resp] at this; omega
  rw [hid0, hid2, hq]

/-- A detection: the initiator's state it consumes, its session and its check `InEq(S(ic), src)`. -/
theorem detect_step (hes : ReachableE rules es) {t : Nat} {k : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Detect k))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b ni ic nr src : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_I id a b ⟪pub "m2", ni⟫ ic))) ∧
      k = ⟪pk(a), b⟫ ∧
      ActionAt (build es) t (LAction.user (Action.Session (pub "I") ⟪pk(a), b⟫
        ⟪ni, nr⟫ src)) ∧
      ActionAt (build es) t (LAction.user (Action.InEq S(ic) src)) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Detect.injEq, reduceCtorEq, false_or] at hm
  subst hm
  obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
  simp only [Prem.fact] at hfu
  exact ⟨_, u, _, _, _, σ.ni, σ.ic, σ.nr, σ.src, hst.event, hu, by simp only [I_detect]; omega, hfu, rfl,
    act_of_step hst (by simp [I_detect]), act_of_step hst (by simp [I_detect])⟩

/-- An initiator's session: the state it consumes, and the next state (with the counter check) or
    a detection. -/
theorem sessI_step (hes : ReachableE rules es) {t : Nat} {k d c : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Session (pub "I") k d c))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b ni ic nr : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_I id a b ⟪pub "m2", ni⟫ ic))) ∧
      k = ⟪pk(a), b⟫ ∧ d = ⟪ni, nr⟫ ∧
      ((ActionAt (build es) t (LAction.user (Action.Eq S(ic) c)) ∧
          es[t + 1]? = some (.st (.user (Fact.St_I id a b (pub "m0") S(ic))))) ∨
        ∃ v1 v2 v3 v4 v5, es[t + 1]? = some (.st (.user (Fact.Remediate_Compromise v1 v2 v3 v4 v5)))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2, pub_eq_pub] at hm; done)
  · simp only [I_m2, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq,
      true_and, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, hst.event, hu, by simp only [I_m2]; omega, hfu, rfl, rfl,
      .inl ⟨act_of_step hst (by simp [I_m2]), hst.conc 0 (by simp [I_m2])⟩⟩
  · simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq,
      true_and, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, hst.event, hu, by simp only [I_detect]; omega, hfu, rfl, rfl,
      .inr ⟨_, _, _, _, _, hst.conc 0 (by simp [I_detect])⟩⟩

/-- A responder's `Begin`: its step `R_m1`, the state it consumes and the state it stores. -/
theorem beginR_step (hes : ReachableE rules es) {j : Nat} {k c : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Begin (pub "R") k c))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b rc ni nr : Bytes), es[j]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < j ∧ es[u]? = some (.st (.user (Fact.St_R id a b (pub "m1") rc))) ∧ k = ⟪b, pk(a)⟫ ∧
      c = S(rc) ∧
      es[j + 1]? = some (.st (.user (Fact.St_R id a b ⟪pub "m2", ni, nr⟫ S(rc)))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2, pub_eq_pub] at hm; done)
  simp only [R_m1, List.mem_cons, List.not_mem_nil, or_false, Action.Begin.injEq, reduceCtorEq,
    true_and] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
  simp only [Prem.fact] at hfu
  exact ⟨_, u, _, _, _, _, _, _, hst.event, hu, by simp only [R_m1]; omega, hfu, rfl, rfl, hst.conc 0 (by simp [R_m1])⟩

end

/-- **`detect_sound`**, proven with both methods (see the header): with neither key compromised
    before the detection, the responder's counter in the step `R_m1` that the initiator's check
    names equals the initiator's counter, so the check `InEq(S(ic), src)` fails. -/
theorem detect_sound_proof : detect_sound := by
  intro tr h hlin hres ki kr t1 hd
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have cv : ∀ {i : Nat} {a : LAction Action}, ActionAt trP.erase i a → ActionAt (build es) i a :=
    fun h => hes_eq ▸ h
  have cv' : ∀ {i : Nat} {a : LAction Action}, ActionAt (build es) i a → ActionAt trP.erase i a :=
    fun h => hes_eq ▸ h
  have hl := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  have hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j := hes_eq ▸ hres.2.2.1
  have heqt : ∀ x y i, ActionAt (build es) i (LAction.user (Action.Eq x y)) → x = y :=
    fun x y i hi => hres.1 x y i (cv' hi)
  rcases Classical.em (∃ t0, t0 < t1 ∧ ActionAt trP.erase t0 (LAction.user (Action.Compromise ki))) with hA | hA
  · exact .inl hA
  rcases Classical.em (∃ t0, t0 < t1 ∧ ActionAt trP.erase t0 (LAction.user (Action.Compromise kr))) with hB | hB
  · exact .inr hB
  exfalso
  -- the detection at `t1`
  obtain ⟨ri1, u, id, a, b, ni, ic, nr, src, he1, hu1, hut, hfu, hk, hsess, hineq⟩ := detect_step hes (cv hd)
  obtain ⟨hki, hkr⟩ := pair_inj' hk
  subst ki kr
  -- labels: the responder's step `R_m1` that the initiator's check names
  obtain ⟨r1', hr1', -, -, -, hIc⟩ := act_inv hinv (cv' hsess)
  rcases hIc rfl (fun x y hm => hres.1 x y t1 ⟨r1', hr1', hm⟩) ni nr rfl with ⟨j, idN, hNj, hBj⟩ |
      ⟨pkI, pkR, jc, hpk, hjc⟩
  rotate_left
  · rw [Trace.erase_prefix] at hjc
    obtain ⟨hjct, hjc⟩ := actionAt_prefix hjc
    obtain ⟨-, hR⟩ := pair_inj' hpk
    rw [← hR] at hjc
    exact hB ⟨jc, hjct, hjc⟩
  rw [Trace.erase_prefix] at hNj hBj
  obtain ⟨hjt, hNj⟩ := actionAt_prefix hNj
  obtain ⟨-, hBj⟩ := actionAt_prefix hBj
  obtain ⟨rj, uR, idR, aR, bR, rc, niR, nrR, hej, huR, huRj, hfuR, hkR, hsrc, -⟩ := beginR_step hes (cv hBj)
  obtain ⟨hbR, hb⟩ := pair_inj' hkR
  subst bR b src
  obtain ⟨na, rfl⟩ := stI_cnt hes u hfu
  obtain ⟨nb, rfl⟩ := stR_cnt hes uR hfuR
  -- each completed responder round goes back to an initiator round with the same counter
  have hi : nb ≤ na := by
    cases nb with
    | zero => exact Nat.zero_le _
    | succ b' =>
      rcases stR_prod2 hes hfuR with ⟨-, -, -, -, -, -, -, -, -, hc0⟩ |
          ⟨e, u2, r2, ph2, c2, he2, hu2, hu2e, hse2, hfu2, hk2⟩
      · exact (pub_ne_S hc0.symm).elim
      rcases hk2 with ⟨-, -, ni', nr', hph⟩ | ⟨ni2, nr2, -, -, hc2, hsR⟩
      · exact (pub_ne_triple hph).elim
      obtain ⟨r2', hr2', -, -, hRc, -⟩ := act_inv hinv (cv' hsR)
      rcases hRc rfl (fun x y hm => hres.1 x y e ⟨r2', hr2', hm⟩) with ⟨j2, hj2⟩ | ⟨pkI, pkR, jc, hpk, hjc⟩
      rotate_left
      · rw [Trace.erase_prefix] at hjc
        obtain ⟨hjce, hjc⟩ := actionAt_prefix hjc
        obtain ⟨hI, -⟩ := pair_inj' hpk
        rw [← hI] at hjc
        exact (hA ⟨jc, by omega, hjc⟩).elim
      rw [Trace.erase_prefix] at hj2
      obtain ⟨hj2e, hj2⟩ := actionAt_prefix hj2
      obtain ⟨ri3, u3, id3, a3, b3, ni3, ic3, nr3, he3, hu3, hu3j, hfu3, hk3, -, hb3⟩ := sessI_step hes (cv hj2)
      obtain ⟨ha3, hb3'⟩ := pair_inj' hk3
      have ha3' := pk_inj ha3
      subst a3 b3
      have hid3 := same_idI hes hpu hfu hfu3
      subst id3
      have h3u := afterI hes hl he3 hu3 hu3j hfu3 he1 hu1 hfu (by omega)
      obtain ⟨a1, b1, p1, n, m, h1, hm, hnm⟩ := I_after hes hl u he3 hu3 hu3j hfu3 h3u hfu
      have hmn := Sn_inj hm
      rcases hb3 with ⟨hEq3, hst3⟩ | ⟨v1, v2, v3, v4, v5, hrem⟩
      · rw [hst3] at h1
        have hS3 := (Fact.St_I.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1)))).2.2.2.2
        have he3' := heqt _ _ _ hEq3
        rw [hS3, ← hc2] at he3'
        have := Sn_inj he3'
        omega
      · rw [hrem] at h1; simp at h1
  -- the initiator's last completed round goes back to an earlier responder step `R_m1`
  have hii : na ≤ nb := by
    cases na with
    | zero => exact Nat.zero_le _
    | succ a' =>
      rcases stI_prod2 hes hfu with ⟨-, -, -, -, -, -, -, -, hph, -⟩ |
          ⟨g, u', rg, ph', c', heg, hu', hu'g, hug, hfu', hk'⟩
      · exact (pub_ne_pair hph.symm).elim
      rcases hk' with ⟨hph0, hcc, p, hgp, hni⟩ | ⟨-, -, -, -, hph, -, -, -⟩
      rotate_left
      · exact (pub_ne_pair hph.symm).elim
      have hni' : ni = freshValue p 32 := (pair_inj' hni).2
      subst c' ni ph'
      rcases stI_prod2 hes hfu' with ⟨-, -, -, -, -, -, -, -, -, hc0⟩ |
          ⟨e, u4, r4, ph4, c4, he4, hu4, hu4e, hse4, hfu4, hk4⟩
      · exact (pub_ne_S hc0.symm).elim
      rcases hk4 with ⟨-, -, p', -, hph4⟩ | ⟨ni4, nr4, src4, -, -, hc4, hs4, heq4⟩
      · exact (pub_ne_pair hph4).elim
      have hc4' : c4 = Sn a' := (S_inj (b := Sn a') hc4.symm)
      have hsrc4 := heqt _ _ _ heq4
      obtain ⟨r4', hr4', -, -, -, hIc4⟩ := act_inv hinv (cv' hs4)
      rcases hIc4 rfl (fun x y hm => hres.1 x y e ⟨r4', hr4', hm⟩) ni4 nr4 rfl with ⟨j', idN', -, hBj'⟩ |
          ⟨pkI, pkR, jc, hpk, hjc⟩
      rotate_left
      · rw [Trace.erase_prefix] at hjc
        obtain ⟨hjce, hjc⟩ := actionAt_prefix hjc
        obtain ⟨-, hR⟩ := pair_inj' hpk
        rw [← hR] at hjc
        exact (hB ⟨jc, by omega, hjc⟩).elim
      rw [Trace.erase_prefix] at hBj'
      obtain ⟨hj'e, hBj'⟩ := actionAt_prefix hBj'
      obtain ⟨rj', uR', idR', aR', bR', rc', niR', nrR', hej', huR', huR'j', hfuR', hkR', hsrc', hnext'⟩ :=
        beginR_step hes (cv hBj')
      obtain ⟨hb1, hb2⟩ := pair_inj' hkR'
      have haR := pk_inj hb2
      subst bR' aR'
      have hrc : rc' = Sn a' := by rw [← hc4']; exact (S_inj (hsrc4.trans hsrc')).symm
      have hidR := same_idR hes hpu hfuR hfuR'
      subst idR'
      -- the nonce of the initiator's round is received by the responder at `j`, after it was generated
      obtain ⟨rN, hrN, -, hniP⟩ := act_inv hinv hNj
      have hpj : p < j := by
        have hw := freshAt_wellFormed (t := p) (Bytes.wellFormed_of_invariant _ _ hniP.1)
        rw [Trace.length_prefix] at hw
        omega
      have hj'u := afterR hes hl hej' huR' huR'j' hfuR' hej huR hfuR (by omega)
      obtain ⟨a1, b1, p1, n, m, h1, hm, hnm⟩ := R_after hes hl uR hej' huR' huR'j' hfuR' hj'u hfuR
      have hmn := Sn_inj hm
      rw [hnext'] at h1
      have hS1 := (Fact.St_R.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1)))).2.2.2.2
      rw [hrc] at hS1
      have := Sn_inj (show Sn (a' + 1) = Sn n from hS1)
      omega
  have hab : na = nb := Nat.le_antisymm hii hi
  subst hab
  exact hres.2.1 _ _ t1 (cv' hineq) rfl

/-- **`unmatching_implies_detect_with_R_uncompromised`**, proven with Bob DyLean's methodology: the
    responder's session at `t1` checked the initiator's signature on `m2`, so (its action invariant)
    the initiator logged the same session, or the initiator's key is compromised. -/
theorem unmatching_implies_detect_with_R_uncompromised_proof : unmatching_implies_detect_with_R_uncompromised := by
  intro tr h _ hres keys nonces1 nonces2 c1 c2 t1 t2 t3 ⟨_, _, _, _, hR⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, -, hRc, -⟩ := act_inv hinv hR
  rcases hRc rfl (fun x y hm => hres.1 x y t1 ⟨ri, hri, hm⟩) with ⟨j, hj⟩ | ⟨pkI, pkR, j, hk, hj⟩
  · rw [Trace.erase_prefix] at hj
    exact .inl ⟨j, (actionAt_prefix hj).2⟩
  · rw [Trace.erase_prefix] at hj
    exact .inr ⟨pkI, pkR, j, hk, (actionAt_prefix hj).2⟩

end counter_example
