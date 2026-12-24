/-
  Design document §16 (D70): `matching_detects_later_misuse` of
  `examples/csf17/iso-iec9798-modified.spthy`, as for `commitment-protocol`
  (`Csf17CommitmentLaterProofs`), combining Bob DyLean's labels with the origin lemmas and `Linear`,
  without hypotheses. The responder's fresh nonce `~nr` (its second fresh value) joins the signed
  `ncc = <ni, ic, ~nr, newcommit>` and the session data `<ni, ic, nr, pk(token), newcommit>`; the
  new token is the step's first fresh value, `freshAt (t - 2)` for a step logged at `t`.
-/
import Distribution.examples.csf17.iso_iec9798_modified.LaterMisuseTheory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace ISO_IEC9798_3_3_Modified

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The usage of a responder token `t` for the keys `pks`, which names both. -/
def tokUsage (pks t : Bytes) : Usage := { type := "CommitToken", tag := "", data := some (node "pair" [pks, t]) }

theorem tokUsage_inj {a b c d : Bytes} (h : tokUsage a b = tokUsage c d) : a = c ∧ b = d := by
  simp only [tokUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  simpa using (node_inj h).2

/-- What a token signs: the responder's `ncc` (with its session), or its new commitment. -/
def tokPred (pks t m : Bytes) (tr : ExecTrace) : Prop :=
  (∃ ni ic nr x k, m = ⟪ni, ic, nr, sign(x, k)⟫ ∧
      ∃ j, ActionAt tr j (LAction.user (Action.Session (pub "R") pks
        ⟪ni, ic, nr, pk(t), sign(x, k)⟫))) ∨
  (∃ pkA pkB ni l, m = ⟪pub "commit", pkB, pkA, ni⟫ ∧ pks = ⟪pkA, pkB⟫ ∧ pkB = pk(l))

theorem tokPred_later {pks t m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : tokPred pks t m tr1) :
    tokPred pks t m tr2 :=
  h.imp (fun ⟨ni, ic, nr, x, k, hm, j, hj⟩ => ⟨ni, ic, nr, x, k, hm, j, actionAt_later hle hj⟩) id

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ pks t, u = tokUsage pks t → tokPred pks t m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h pks t hu
    exact tokPred_later (Trace.erase.mono tr1 tr2 hle) (h pks t hu)
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An agent key `x`: corrupt once `Compromise(pk(x))` is logged. -/
def compLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Compromise pk(x)))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- A responder token: corrupt once `CompromiseToken(pks, t)` is logged. -/
def tokLabel (pks t : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.CompromiseToken pks t))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

def agentKey (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = compLabel k ∧ k.HasUsage Usage.nothing tr

/-- An honest responder token for the keys `pks`. -/
def tokOk (pks t : Bytes) (tr : ProofTrace) : Prop :=
  t.Invariant tr ∧ t.label tr = tokLabel pks t ∧ t.HasUsage (tokUsage pks t) tr

theorem tokOk_later {pks t : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : tokOk pks t tr1) : tokOk pks t tr2 :=
  lift3 hle h

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_AgentKey k => agentKey k tr
    | .F_TokenState pkA pkB tok => tokOk ⟪pkA, pkB⟫ tok tr
    | .St_I _ ltkA pkB x commitmsg commit => agentKey ltkA tr ∧ pkB.Publishable tr ∧
        (∀ ni, x = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧ commitmsg.Publishable tr ∧ commit.Publishable tr
    | .St_R _ ltkB pkA commit token => agentKey ltkB tr ∧ pkA.Publishable tr ∧ commit.Publishable tr ∧
        (token = pub "notoken" ∨ tokOk ⟪pkA, pk(ltkB)⟫ token tr)
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have P := fun (x : Bytes) (hx : x.Publishable tr1) => Bytes.Publishable.mono_fast x tr1 tr2 hle hx
    cases f with
    | F_AgentKey k => exact lift3 hle h
    | F_TokenState pkA pkB tok => exact tokOk_later hle h
    | St_I _ ltkA pkB x commitmsg commit =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨lift3 hle h1, P _ h2, fun ni hx => P _ (h3 ni hx), P _ h4, P _ h5⟩
    | St_R _ ltkB pkA commit token =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨lift3 hle h1, P _ h2, P _ h3, h4.imp id (tokOk_later hle)⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Session r k d =>
        (r = pub "R" → ∀ ni ic nr pt nc, d = ⟪ni, ic, nr, pt, nc⟫ → ∃ nt pkA pkB, k = ⟪pkA, pkB⟫ ∧
          nc = sign(⟪pub "commit", pkB, pkA, ni⟫, nt) ∧ tokOk k nt tr ∧
          nt = freshAt (tr.length - 2)) ∧
        (r = pub "I" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
          ∀ ni commit nr proof nc, d = ⟪ni, commit, nr, proof, nc⟫ → ∀ x k', commit = sign(x, k') →
            ∀ pks' t, proof = pk(t) →
            t.label tr = tokLabel pks' t → t.HasUsage (tokUsage pks' t) tr →
            (tokLabel pks' t).IsCorrupt tr.erase ∨
              ∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "R") pks' ⟪ni, commit, nr, pk(t), nc⟫)))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsign (m k : Bytes) : sign(m, k) = node "sign" [m, k] := app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [hpk, hpk] at h; simpa using (node_inj h).2

theorem sign_inj {a b c d : Bytes} (h : sign(a, b) = sign(c, d)) : a = c ∧ b = d := by
  rw [hsign, hsign] at h; simpa using (node_inj h).2

theorem sign_ne_pk {a b c : Bytes} (h : sign(a, b) = pk(c)) : False := by
  rw [hsign, hpk] at h; exact absurd (node_inj h).1 (by decide)

theorem pub_ne_pair {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

theorem pk_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr) : pk(x).Publishable tr := by
  rw [hpk]; exact pk_publishable h

theorem sign_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Publishable tr) :
    sign(m, k).Publishable tr := by
  rw [hsign]; exact sign_publishable hm.1 hk.1 (.inr hk)

/-- A signature under an agent key (whose signature predicate is trivial). -/
theorem sign_agent {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : agentKey k tr) :
    sign(m, k).Publishable tr := by
  rw [hsign]
  rcases hk.2.2 with hu | hu
  · exact sign_publishable hm.1 hk.1 (.inl (by
      rw [hu]; intro pks t h; exact absurd (congrArg Usage.type h) (by simp [Usage.nothing, tokUsage])))
  · exact sign_publishable hm.1 hk.1 (.inr ⟨hk.1, hu⟩)

theorem verify_true {s m p : Bytes} (h : verify(s, m, p) = true()) :
    ∃ k, s = sign(m, k) ∧ p = pk(k) := by
  rw [htrue] at h
  rcases app_verify sig_known rfl s m p with ⟨k, hs, hp, -⟩ | hv
  · exact ⟨k, by rw [hsign]; exact hs, by rw [hpk]; exact hp⟩
  · rw [hv] at h
    exact absurd (node_inj h).1 (by decide)

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInvF RegisterKey (fun _ _ => (fun x => compLabel x, Usage.nothing)) :=
  RuleInv.toF ⟨by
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

theorem compromise_ok : RuleInvF CompromiseKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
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

theorem stateCompromise_ok : RuleInvF State_Compromise (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h := hprems (Prem.persistent (LFact.user (Fact.F_TokenState σ.pkA σ.pkB σ.curtok))) (by simp [State_Compromise])
    simp only [Prem.fact, stateInv_user] at h
    have h : tokOk ⟪σ.pkA, σ.pkB⟫ σ.curtok tr := h
    refine ⟨by simp [eventInv_mkInstance, State_Compromise, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [State_Compromise], ?_⟩⟩
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    have h' := tokOk_later hle h
    intro o ho
    simp only [State_Compromise, List.mem_singleton] at ho
    subst ho
    refine ⟨h'.1, ?_⟩
    rw [h'.2.1]
    exact fun trL hL _ => ⟨j, actionAt_later hL (hj _ (by simp [State_Compromise]))⟩⟩

theorem uninit_pub {tr : ProofTrace} : sign(pub "uninitialized", pub "notoken").Publishable tr :=
  sign_pub (pub_publishable _ _) (pub_publishable _ _)

theorem bindInit_ok : RuleInvF BindState_Init (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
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
    exact ⟨lift3 hle ha, pk_pub (lift3 hle hb).1, fun ni hx => (pub_ne_pair hx).elim, pub_publishable _ _, uninit_pub⟩⟩

theorem bindResp_ok : RuleInvF BindState_Resp (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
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
    exact ⟨lift3 hle hb, pk_pub (lift3 hle ha).1, uninit_pub, .inl rfl⟩⟩

theorem i1_ok : RuleInvF I_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkA σ.pkB (pub "m1") σ.commitmsg σ.commit))) (by simp [I_1])
  simp only [Prem.fact, stateInv_user] at h
  have h : agentKey σ.ltkA tr ∧ σ.pkB.Publishable tr ∧
      (∀ ni, pub "m1" = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧
      σ.commitmsg.Publishable tr ∧ σ.commit.Publishable tr := h
  obtain ⟨hA, hB, -, hcm, hc⟩ := h
  refine ⟨by simp [eventInv_mkInstance, I_1, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hni : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
  have hA' := lift3 hle hA
  have hB' := Bytes.Publishable.mono_fast _ _ _ hle hB
  have hm1 : ⟪pub "1", pk(σ.ltkA), σ.pkB, fr[0], σ.commit⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hA'.1, hB', hni, Bytes.Publishable.mono_fast _ _ _ hle hc⟩
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [I_1, List.mem_singleton] at hc'
    subst hc'
    refine ⟨hA', hB', fun ni hx => ?_, Bytes.Publishable.mono_fast _ _ _ hle hcm, Bytes.Publishable.mono_fast _ _ _ hle hc⟩
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and] at this
    rw [← this]
    exact hni
  · intro o ho
    simp only [I_1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hm1, sign_agent hm1 hA'⟩⟩

/-- The labels and usages of `R`'s fresh token: the responder token of its keys. -/
def r2L (σ : R.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=
  if i = 0 then
    (fun v => tokLabel ⟪σ.pkA, pk(σ.ltkB)⟫ v,
     fun v => tokUsage ⟪σ.pkA, pk(σ.ltkB)⟫ v)
  else (fun _ => Label.pub, fun _ => Usage.nothing)

theorem r2_ok : RuleInvU R r2L := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_R σ.id σ.ltkB σ.pkA σ.commit σ.token))) (by simp [R])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "1", σ.pkA, pk(σ.ltkB), σ.ni,
    σ.icommit⟫, σ.sig⟫)) (by simp [R])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkB tr ∧ σ.pkA.Publishable tr ∧ σ.commit.Publishable tr ∧
    (σ.token = pub "notoken" ∨ tokOk ⟪σ.pkA, pk(σ.ltkB)⟫ σ.token tr) := h1
  obtain ⟨hB, hpA, -, htok⟩ := h1
  have hm1 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "1", σ.pkA, pk(σ.ltkB), σ.ni, σ.icommit⟫ (by simp)
  have hni := tuple_args_publishable sig_known rfl hm1 (by simp) σ.ni (by simp)
  have hic := tuple_args_publishable sig_known rfl hm1 (by simp) σ.icommit (by simp)
  have g0 := hfr 0 (by decide)
  have hT : tokOk ⟪σ.pkA, pk(σ.ltkB)⟫ fr[0] tr := g0
  have g1 := hfr 1 (by decide)
  have hl1 : fr[1].label tr = Label.pub := g1.2.1
  have hx0 : fr[0] = freshAt (tr.length - 2) := (hfresh 0 (by decide)).2
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun _ ni ic nr pt nc hd => ?_, fun hr => absurd (pub_eq_pub.1 hr) (by decide)⟩
    have := tuple_inj sig_known rfl (by simp) hd
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact ⟨fr[0], σ.pkA, pk(σ.ltkB), rfl, rfl, hT, hx0⟩
  have hj : ∀ a ∈ R.actions σ fr, ActionAt tr'.erase tr.length (LAction.user a) :=
    fun a ha => actionAt_of_loggedAt hlog ha
  have hT' := tokOk_later hle hT
  have h1' := lift3 hle g1
  have hnr : (fr[1]).Publishable tr' := pub_label h1'.1 (h1'.2.1.trans (by rfl))
  have hB' := lift3 hle hB
  have hpA' := Bytes.Publishable.mono_fast _ _ _ hle hpA
  have hni' := Bytes.Publishable.mono_fast _ _ _ hle hni
  have hic' := Bytes.Publishable.mono_fast _ _ _ hle hic
  have hcm : ⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hB'.1, hpA', hni'⟩
  -- the new commitment, signed with the new token
  have hnc : sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0]).Publishable tr' := by
    rw [hsign]
    rcases hT'.2.2 with hu | hu
    · refine sign_publishable hcm.1 hT'.1 (.inl ?_)
      rw [hu]
      intro pks t he
      obtain ⟨rfl, rfl⟩ := tokUsage_inj he
      exact .inr ⟨σ.pkA, pk(σ.ltkB), σ.ni, σ.ltkB, rfl, rfl, rfl⟩
    · exact sign_publishable hcm.1 hT'.1 (.inr ⟨hT'.1, hu⟩)
  -- the ncc, signed with the old token
  have hncc : sign(⟪σ.ni, σ.icommit, fr[1],
      sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0])⟫, σ.token).Publishable tr' := by
    have hm : ⟪σ.ni, σ.icommit, fr[1],
        sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0])⟫.Publishable tr' := by
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hni', hic', hnr, hnc⟩
    rcases htok with htk | htk
    · rw [htk]; exact sign_pub hm (pub_publishable _ _)
    · have htk' := tokOk_later hle htk
      rw [hsign]
      rcases htk'.2.2 with hu | hu
      · refine sign_publishable hm.1 htk'.1 (.inl ?_)
        rw [hu]
        intro pks t he
        obtain ⟨rfl, rfl⟩ := tokUsage_inj he
        exact .inl ⟨σ.ni, σ.icommit, fr[1], _, _, rfl, tr.length, hj _ (by simp [R] <;> rfl)⟩
      · exact sign_publishable hm.1 htk'.1 (.inr ⟨htk'.1, hu⟩)
  have htokI : σ.token.Invariant tr' := by
    rcases htok with htk | htk
    · rw [htk]; exact (pub_publishable _ _).1
    · exact (tokOk_later hle htk).1
  have hm2 : ⟪pub "2", pk(σ.ltkB), σ.pkA, fr[1], σ.ni, pk(σ.token),
      sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0]),
      sign(⟪σ.ni, σ.icommit, fr[1],
        sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0])⟫, σ.token)⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hB'.1, hpA', hnr, hni', pk_pub htokI, hnc, hncc⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hB', hpA', hnc, .inr hT'⟩
    · exact hT'
  · intro o ho
    simp only [R, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hm2, sign_agent hm2 hB'⟩⟩

/-- The initiator's checks: a token signature on its `ncc` under an honest token is the responder's,
    unless the token is corrupt. -/
theorem session_I {tr : ProofTrace} {ni commit nr proof nc nccsig : Bytes} (hsg : nccsig.Publishable tr)
    (e3 : verify(nccsig, ⟪ni, commit, nr, nc⟫, proof) = true())
    {x k' : Bytes} (hc : commit = sign(x, k')) {pks' t : Bytes} (hp : proof = pk(t))
    (hl : t.label tr = tokLabel pks' t) (hu : t.HasUsage (tokUsage pks' t) tr) :
    (tokLabel pks' t).IsCorrupt tr.erase ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "R") pks' ⟪ni, commit, nr, pk(t), nc⟫)) := by
  obtain ⟨k3, hs3, hp3⟩ := verify_true e3
  rw [hp] at hp3
  obtain rfl := pk_inj hp3
  rw [hs3, hsign] at hsg
  rcases sign_inv hsg with hsp | hkp
  · rcases hu with hu | hu
    · rw [hu] at hsp
      rcases hsp pks' t rfl with ⟨ni', ic', nr', x', k'', hm, j, hj⟩ | ⟨pkA, pkB, n, l, hm, -, hpk⟩
      · have := tuple_inj sig_known rfl (by simp) hm
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact .inr ⟨j, hj⟩
      · have := tuple_inj sig_known rfl (by simp) hm
        simp only [List.cons.injEq, and_true] at this
        rw [hc, hpk] at this
        exact (sign_ne_pk this.2.1).elim
    · left; have := corrupt_of_canFlow hu; rwa [hl] at this
  · left; have := corrupt_of_canFlow hkp.2; rwa [hl] at this

theorem icompleted_ok : RuleInvF I_2_complete (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkA σ.pkB ⟪pub "m2", σ.ni⟫ σ.commitmsg
    σ.commit))) (by simp [I_2_complete])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof,
    σ.newcommit, σ.nccsig⟫, σ.sig⟫)) (by simp [I_2_complete])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkA tr ∧ σ.pkB.Publishable tr ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧
      σ.commitmsg.Publishable tr ∧ σ.commit.Publishable tr := h1
  obtain ⟨hA, hB, hn, -, -⟩ := h1
  have hni := hn σ.ni rfl
  have hm2 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof, σ.newcommit, σ.nccsig⟫ (by simp)
  have hnew := tuple_args_publishable sig_known rfl hm2 (by simp) σ.newcommit (by simp)
  have hncc := tuple_args_publishable sig_known rfl hm2 (by simp) σ.nccsig (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [I_2_complete]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_2_complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun hr => absurd (pub_eq_pub.1 hr) (by decide), fun _ heq ni commit nr proof nc hd x k' hc pks' t hp hl hu => ?_⟩
    have := tuple_inj sig_known rfl (by simp) hd
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact session_I hncc (heq _ _ (by simp [I_2_complete])) hc hp hl hu
  intro c hc
  simp only [I_2_complete, List.mem_singleton] at hc
  subst hc
  refine ⟨lift3 hle hA, Bytes.Publishable.mono_fast _ _ _ hle hB, fun ni hx => (pub_ne_pair hx).elim, ?_,
    Bytes.Publishable.mono_fast _ _ _ hle hnew⟩
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨pub_publishable _ _, Bytes.Publishable.mono_fast _ _ _ hle hB, pk_pub (lift3 hle hA).1,
    Bytes.Publishable.mono_fast _ _ _ hle hni⟩⟩

theorem idetect_ok : RuleInvF I_2_detect (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof,
    σ.newcommit, σ.nccsig⟫, σ.sig⟫)) (by simp [I_2_detect])
  simp only [Prem.fact, stateInv_In] at h2
  have hm2 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof, σ.newcommit, σ.nccsig⟫ (by simp)
  have hncc := tuple_args_publishable sig_known rfl hm2 (by simp) σ.nccsig (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [I_2_detect]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_2_detect, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun hr => absurd (pub_eq_pub.1 hr) (by decide), fun _ heq ni commit nr proof nc hd x k' hc pks' t hp hl hu => ?_⟩
    have := tuple_inj sig_known rfl (by simp) hd
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact session_I hncc (heq _ _ (by simp [I_2_detect])) hc hp hl hu
  intro c hc
  simp only [I_2_detect, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toU⟩
  · exact ⟨_, compromise_ok.toU⟩
  · exact ⟨_, stateCompromise_ok.toU⟩
  · exact ⟨_, bindInit_ok.toU⟩
  · exact ⟨_, bindResp_ok.toU⟩
  · exact ⟨_, i1_ok.toU⟩
  · exact ⟨_, r2_ok⟩
  · exact ⟨_, icompleted_ok.toU⟩
  · exact ⟨_, idetect_ok.toU⟩

/-! ## The initiator's state chain (origin lemmas and `Linear`) -/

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

theorem pair2 {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple_hd {a a' b b' : Bytes} {r r' : List Bytes} (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) :
    a = a' := by
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h
  have := (node_inj h).2
  simp only [List.cons.injEq] at this
  exact this.1

theorem fv0 {n : Nat} (b : Nat) (h : 0 < n) : (freshVec b n)[0] = freshValue b 32 := by
  rw [freshVec_get _ _ 0 h]; rfl

/-- How a stored initiator state was made. -/
theorem sti_step (hes : ReachableE rules es) {t : Nat} {id a b x cm c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_I id a b x cm c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ t = pre.length + 2 ∧ id = freshValue pre.length 32 ∧
       a = σ.ltkA ∧ b = pk(σ.ltkB) ∧ x = pub "m1") ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (x' cm' c' : Bytes), es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧
       u < e ∧ es[u]? = some (.st (.user (Fact.St_I id a b x' cm' c'))) ∧ t = e + 1 ∧
       ∀ n, x = ⟪pub "m2", n⟫ → ∃ pre σ hs, StepAt rules es pre I_1 σ hs ∧ e = pre.length + 1 ∧
         n = freshValue pre.length 32) := by
  obtain ⟨pre, r, σ, hs, c0, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R,
    I_2_complete, I_2_detect] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hc hf
    match c0, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, -⟩ := hf
      exact .inl ⟨pre, σ, hs, hstep, rfl, h1.symm.trans (fv0 _ (by decide)), h2.symm, h3.symm, h4.symm⟩
  · simp only [I_1, List.length_cons, List.length_nil] at hc hf
    match c0, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, -⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr ⟨_, _, u, _, _, _, hstep.event, hu, by simp only [I_1]; omega, hfu, rfl, fun n hn => ⟨pre, σ, hs, hstep, rfl, ?_⟩⟩
      rw [← h4] at hn
      exact (pair2 hn).2.symm.trans (fv0 _ (by decide))
  · simp only [I_2_complete, List.length_cons, List.length_nil] at hc hf
    match c0, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, h4, -⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr ⟨_, _, u, _, _, _, hstep.event, hu, by simp only [I_2_complete]; omega, hfu, rfl, fun n hn => ?_⟩
      rw [← h4] at hn; exact (pub_ne_pair hn).elim

/-- Every stored initiator state goes back to its `BindState_Init`. -/
theorem sti_root (hes : ReachableE rules es) : ∀ t : Nat, ∀ {id a b x cm c : Bytes},
    es[t]? = some (.st (.user (Fact.St_I id a b x cm c))) →
    ∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ pre.length + 2 ≤ t ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro id a b x cm c ht
  rcases sti_step hes ht with ⟨pre, σ, hs, hst, rfl, h1, h2, h3, -⟩ | ⟨e, ri, u, x', cm', c', -, -, hue, hfu, rfl, -⟩
  · exact ⟨pre, σ, hs, hst, Nat.le_refl _, h1, h2, h3⟩
  · obtain ⟨pre, σ, hs, hst, hle, h1, h2, h3⟩ := ih u (by omega) hfu
    exact ⟨pre, σ, hs, hst, by omega, h1, h2, h3⟩

/-- **Of two stored states of one session, the earlier is consumed before the later is stored.** -/
theorem no_overlap (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 x1 m1 c1 a2 b2 x2 m2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_I id a1 b1 x1 m1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_I id a2 b2 x2 m2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ t1 ∈ ri.linear ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 x1 m1 c1 a2 b2 x2 m2 c2 h12 ht1 ht2
  rcases sti_step hes ht2 with ⟨pre, σ, hs, hst, rfl, hid, -, -, -⟩ | ⟨e, ri, u, x', cm', c', he, hu, hue, hfu, rfl, -⟩
  · obtain ⟨pre', σ', hs', hst', hle, hid', -, -⟩ := sti_root hes t1 ht1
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


theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- Initiator states with the same keys belong to one session (`pairings_unique`). -/
theorem same_id (hes : ReachableE rules es)
    (hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j)
    {u0 u2 : Nat} {id0 id2 a b x0 m0 c0 x2 m2 c2 : Bytes}
    (h0 : es[u0]? = some (.st (.user (Fact.St_I id0 a b x0 m0 c0))))
    (h2 : es[u2]? = some (.st (.user (Fact.St_I id2 a b x2 m2 c2)))) : id0 = id2 := by
  obtain ⟨q0, σ0, hs0, hst0, -, hid0, ha0, hb0⟩ := sti_root hes u0 h0
  obtain ⟨q2, σ2, hs2, hst2, -, hid2, ha2, hb2⟩ := sti_root hes u2 h2
  have hk : σ0.ltkB = σ2.ltkB := pk_inj (hb0.symm.trans hb2)
  have hP0 := act_of_step hst0 (a := Action.Paired (freshVec q0.length BindState_Init.nFresh)[0] (pub "I") σ0.ltkA σ0.ltkB)
    (by simp [BindState_Init])
  have hP2 := act_of_step hst2 (a := Action.Paired (freshVec q2.length BindState_Init.nFresh)[0] (pub "I") σ2.ltkA σ2.ltkB)
    (by simp [BindState_Init])
  rw [← ha2, ha0, ← hk] at hP2
  have := hpu _ _ _ _ _ _ _ ⟨hP0, hP2⟩
  have hq : q0.length = q2.length := by simp only [BindState_Init] at this; omega
  rw [hid0, hid2, hq]


/-- A responder state's token: `'notoken'`, or the fresh value of an earlier step. -/
theorem str_token (hes : ReachableE rules es) {s : Nat} {id b a c t : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.St_R id b a c t)))) :
    t = pub "notoken" ∨ ∃ p, t = freshValue p 32 ∧ p < s := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R, I_2_complete, I_2_detect] at hm; done)
  · simp only [BindState_Resp, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      exact .inl hf.2.2.2.2.symm
  · simp only [R, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      exact .inr ⟨pre.length, hf.2.2.2.2.symm.trans (fv0 _ (by decide)), by simp only [R]; omega⟩
    | 1, _ => simp at hf

/-- A token whose state is compromised was generated before the compromise. -/
theorem ctok_src (hes : ReachableE rules es) {c : Nat} {pks k : Bytes}
    (h : ActionAt (build es) c (LAction.user (Action.CompromiseToken pks k))) : ∃ p, k = freshValue p 32 ∧ p + 3 < c := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R, I_2_complete, I_2_detect] at hm; done)
  simp only [State_Compromise, List.mem_singleton, Action.CompromiseToken.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨f, hlt, hf⟩ := prem_get hst 0 (by simp [State_Compromise])
  simp only [State_Compromise, List.getElem_cons_zero, Prem.fact] at hf
  obtain ⟨pre', r', σ', hs', k', hk', hstep', hf', rfl⟩ := fact_origin hes hf
  have hm' : _ ∈ _ := List.getElem_mem hk'
  rw [hf'] at hm'
  rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R, I_2_complete, I_2_detect] at hm'; done)
  simp only [R, List.length_cons, List.length_nil] at hk' hf'
  match k', hk' with
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_TokenState.injEq] at hf'
    exact ⟨pre'.length, hf'.2.2.symm.trans (fv0 _ (by decide)), by simp only [R, State_Compromise] at hlt ⊢; omega⟩
  | 0, _ => simp at hf'

/-- An initiator's `Session`: the state `<'m2', ni>` it consumes, and what it stores (the next
    state, or `Remediate_R` with `Detect`). -/
theorem sess_step (hes : ReachableE rules es) {t : Nat} {pks d : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Session (pub "I") pks d))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b ni cm c nr proof nc : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_I id a b ⟪pub "m2", ni⟫ cm c))) ∧
      pks = ⟪pk(a), b⟫ ∧ d = ⟪ni, c, nr, proof, nc⟫ ∧
      ((LAction.user (Action.Eq verify(c, cm, proof) true()) ∈ ri.actions ∧
        es[t + 1]? = some (.st (.user (Fact.St_I id a b (pub "m1") ⟪pub "commit", b, pk(a), ni⟫ nc)))) ∨
        (ActionAt (build es) t (LAction.user (Action.Detect pks)) ∧
          ∃ v1 v2 v3 v4 v5 v6, es[t + 1]? = some (.st (.user (Fact.Remediate_R v1 v2 v3 v4 v5 v6))))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R, I_2_complete, I_2_detect, pub_eq_pub] at hm; done)
  · simp only [I_2_complete, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq,
      true_and, false_or] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, _, _, _, hst.event, hu, by simp only [I_2_complete]; omega, hfu, rfl, rfl,
      .inl ⟨by simp [Rule.instAt, mkInstance, I_2_complete], hst.conc 0 (by simp [I_2_complete])⟩⟩
  · simp only [I_2_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq,
      true_and, false_or] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, _, _, _, hst.event, hu, by simp only [I_2_detect]; omega, hfu, rfl, rfl,
      .inr ⟨act_of_step hst (by simp [I_2_detect]), _, _, _, _, _, _, hst.conc 0 (by simp [I_2_detect])⟩⟩

/-- How a stored initiator state was made, with the step's facts. -/
theorem sti_step2 (hes : ReachableE rules es) {s : Nat} {id a b x cm c : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.St_I id a b x cm c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_Init σ hs ∧ s = pre.length + 2 ∧ id = freshValue pre.length 32) ∨
    (∃ e u ri x0, es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧ u < e ∧ s = e + 1 ∧
      es[u]? = some (.st (.user (Fact.St_I id a b x0 cm c)))) ∨
    (∃ e u ri ni cm0 c0 nr proof, es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧ u < e ∧ s = e + 1 ∧
      es[u]? = some (.st (.user (Fact.St_I id a b ⟪pub "m2", ni⟫ cm0 c0))) ∧
      cm = ⟪pub "commit", b, pk(a), ni⟫ ∧
      ActionAt (build es) e (LAction.user (Action.Session (pub "I") ⟪pk(a), b⟫
        ⟪ni, c0, nr, proof, c⟫)) ∧
      ActionAt (build es) e (LAction.user (Action.Eq verify(c0, cm0, proof) true()))) := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R, I_2_complete, I_2_detect] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      exact .inl ⟨pre, σ, hs', hstep, rfl, hf.1.symm.trans (fv0 _ (by decide))⟩
  · simp only [I_1, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, -, h5, h6⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3, h5, h6] at hfu
      exact .inr (.inl ⟨_, u, _, _, hstep.event, hu, by simp only [I_1]; omega, rfl, hfu⟩)
  · simp only [I_2_complete, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, -, h5, h6⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr (.inr ⟨_, u, _, σ.ni, σ.commitmsg, σ.commit, σ.nr, σ.proof, hstep.event, hu, by simp only [I_2_complete]; omega, rfl, hfu, ?_, ?_, ?_⟩)
      · rw [← h5, ← h2, ← h3]
      · rw [← h2, ← h3, ← h6]; exact act_of_step hstep (by simp [I_2_complete])
      · exact act_of_step hstep (by simp [I_2_complete])

/-- A responder's `Session` names the token of the state it consumed. -/
theorem sessR_tok (hes : ReachableE rules es) {r : Nat} {pks d : Bytes}
    (h : ActionAt (build es) r (LAction.user (Action.Session (pub "R") pks d))) :
    ∃ (u : Nat) (id b a c t ni ic nr nc : Bytes), u < r ∧ es[u]? = some (.st (.user (Fact.St_R id b a c t))) ∧
      d = ⟪ni, ic, nr, pk(t), nc⟫ := by
  obtain ⟨pre, rr, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R, I_2_complete, I_2_detect, pub_eq_pub] at hm; done)
  simp only [R, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq, true_and,
    false_or] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u, -, hlt, hfu⟩ := prem_first hst rfl rfl
  simp only [Prem.fact] at hfu
  exact ⟨u, _, _, _, _, _, _, _, _, _, by simp only [R]; omega, hfu, rfl⟩

theorem fresh_ne_pub {n : Nat} {s : String} (h : freshValue n 32 = pub s) : False := by
  have := isFresh_freshValue n
  rw [h] at this
  simp [isFresh, pub, bytes_disjoint.rnd_lit] at this

end

/-- **`matching_detects_later_misuse`**, proven with both methods. The `Session('R')` at `t0` holds
    `ncc = sign(m, ~nt0)` for an honest token `~nt0` (labels); the initiator stores `ncc` at
    `t1 + 1` as its commitment. Along its state chain up to `t3` (entries), each commitment is
    `sign(cm, ~k)` for an honest token `~k` generated at or after `t0 - 2`: a step `I_2_complete`
    with proof `pk(~k)` checks a token signature, which (labels) comes from a responder session
    logging the next token, unless `~k` is corrupt, which needs `CompromiseToken` after `t0`. -/
theorem matching_detects_later_misuse_proof : matching_detects_later_misuse := by
  intro tr h hlin hres pks data data2 t0 t1 t3 ⟨h01, h13, hR0, hI1, hI3, hnd, hnc⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have cv : ∀ {i : Nat} {a : LAction Action}, ActionAt trP.erase i a → ActionAt (build es) i a :=
    fun h => hes_eq ▸ h
  have hl := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  have hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j := hes_eq ▸ hres.2.2.1
  have heqt : ∀ x y i, ActionAt (build es) i (LAction.user (Action.Eq x y)) → x = y :=
    fun x y i hi => hres.1 x y i (hes_eq ▸ hi)
  have hlen : ∀ {i : Nat} {ri : RuleInstance Action}, trP.erase.EventLoggedAt ri i → (trP.prefix i).length = i := by
    intro i ri hri
    have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
    rw [Trace.length_erase] at this
    rw [Trace.length_prefix]; omega
  -- the initiator's session at `t1`
  obtain ⟨ri1, u1, id1, a1, b1, ni1, cm1, c1, nr1, proof1, nc1, he1, hu1, hu1t, hf1, hpks, hd1, hb1⟩ :=
    sess_step hes (cv hI1)
  subst pks data
  -- the responder's session at `t0`: `ncc = sign(m, ~nt0)` for an honest token
  obtain ⟨r0, hr0, -, hR0c, -⟩ := act_inv hinv hR0
  obtain ⟨nt0, pkA, pkB, hpk0, hnc1, htok0, hnt0⟩ := hR0c rfl ni1 c1 nr1 proof1 nc1 rfl
  obtain ⟨hA, hB⟩ := pair2 hpk0
  subst pkA pkB
  rw [hlen hr0] at hnt0
  -- the initiator's session at `t3`: not a detection, so it checked its commitment
  obtain ⟨ri3, u3, id3, a3, b3, ni3, cm3, c3, nr3, proof3, nc3, he3, hu3, hu3t, hf3, hpks3, hd3, hb3⟩ :=
    sess_step hes (cv hI3)
  obtain ⟨hEq3, -⟩ := hb3.resolve_right (fun ⟨hD, _⟩ => hnd (hes_eq ▸ hD))
  obtain ⟨ha3, hb3'⟩ := pair2 hpks3
  have ha3' := pk_inj ha3
  subst a3 b3 data2
  have hid3 := same_id hes hpu hf1 hf3
  subst id3
  -- a compromised token generated at or after `t0 - 2` contradicts the premise
  have hcorr : ∀ (e : Nat) (k : Bytes) (p : Nat), e ≤ t3 → k = freshValue p 32 → t0 ≤ p + 2 →
      (tokLabel ⟪pk(a1), b1⟫ k).IsCorrupt (trP.prefix e).erase → False := by
    intro e k p he hk hp ⟨j, hj⟩
    rw [Trace.erase_prefix] at hj
    obtain ⟨hje, hj⟩ := actionAt_prefix hj
    obtain ⟨p', hk', hp'⟩ := ctok_src hes (cv hj)
    have := (freshValue_inj₂ (hk.symm.trans hk')).1
    exact hnc ⟨j, k, by omega, by omega, hj⟩
  -- a state of `id1` consumed after `t1` was stored after `t1`
  have hafter : ∀ {u e : Nat} {ri : RuleInstance Action} {a b x0 cm0 c0 : Bytes}, t1 < e → u < e →
      es[e]? = some (.ev ri) → u ∈ ri.linear → es[u]? = some (.st (.user (Fact.St_I id1 a b x0 cm0 c0))) →
      t1 < u := by
    intro u e ri a b x0 cm0 c0 h1e hue he hu hfu
    rcases Nat.lt_trichotomy u u1 with h | h | h
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlap hes hl u1 h hfu hf1
      have := same_consumer hl hc he huc hu
      omega
    · subst h
      have := same_consumer hl he he1 hu hu1
      omega
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlap hes hl u h hf1 hfu
      have := same_consumer hl hc he1 huc hu1
      omega
  -- the chain invariant
  have G : ∀ s, s ≤ t3 → t1 < s → ∀ {x cm c : Bytes}, es[s]? = some (.st (.user (Fact.St_I id1 a1 b1 x cm c))) →
      ∃ k p q, c = sign(cm, k) ∧ k = freshValue p 32 ∧ t0 ≤ p + 2 ∧ q ≤ s ∧
        tokOk ⟪pk(a1), b1⟫ k (trP.prefix q) := by
    intro s
    induction s using Nat.strongRecOn with
    | _ s ih =>
    intro hs3 h1s x cm c hs
    rcases Nat.lt_or_ge (t1 + 1) s with hgt | hle
    · rcases sti_step2 hes hs with ⟨pre, σ, hs', hst, hsp, hid⟩ | ⟨e, u, ri, x0, he, hu, hue, hse, hfu⟩ |
          ⟨e, u, ri, ni, cm0, c0, nr, proof, he, hu, hue, hse, hfu, hcm, hsess, heq⟩
      · obtain ⟨pre', σ', hs'', hst', hle', hid', -, -⟩ := sti_root hes u1 hf1
        have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
          simp only [Nat.add_zero]; exact hid.symm.trans hid'
        obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
        omega
      · obtain ⟨k, p, q, hc, hk, hp, hq, htok⟩ := ih u (by omega) (by omega) (hafter (by omega) hue he hu hfu) hfu
        exact ⟨k, p, q, hc, hk, hp, by omega, htok⟩
      · obtain ⟨k, p, q, hc0, hk, hp, hq, htok⟩ :=
          ih u (by omega) (by omega) (hafter (by omega) hue he hu hfu) hfu
        obtain ⟨k', hs', hp'⟩ := verify_true (heqt _ _ _ heq)
        rw [hc0] at hs'
        rw [← (sign_inj hs').2] at hp'
        rw [← hes_eq] at hsess
        obtain ⟨ri', hri', -, -, hIc⟩ := act_inv hinv hsess
        have htokE := tokOk_later (Trace.prefix.mono_index trP q e (by omega)) htok
        rcases hIc rfl (fun x y hm => hres.1 x y e ⟨ri', hri', hm⟩) ni c0 nr proof c rfl cm0 k hc0 _ k hp'
            htokE.2.1 htokE.2.2 with hcor | ⟨j, hj⟩
        · exact (hcorr e k p (by omega) hk hp hcor).elim
        · rw [Trace.erase_prefix] at hj
          obtain ⟨hje, hj⟩ := actionAt_prefix hj
          obtain ⟨rj, hrj, -, hRc, -⟩ := act_inv hinv hj
          obtain ⟨nt, pkA', pkB', hpk', hcn, htok', hnt⟩ := hRc rfl ni c0 nr pk(k) c rfl
          obtain ⟨hA', hB'⟩ := pair2 hpk'
          subst pkA' pkB'
          rw [hlen hrj] at hnt
          obtain ⟨u', id', b', a', c', t', ni', ic', nr', nc', hu'j, hfu', hd'⟩ := sessR_tok hes (cv hj)
          have hdd := tuple_inj sig_known rfl (by simp) hd'
          simp only [List.cons.injEq, and_true] at hdd
          have hkt := pk_inj hdd.2.2.2.1
          rcases str_token hes hfu' with htn | ⟨p'', htp, hp''⟩
          · rw [← hkt, hk] at htn; exact (fresh_ne_pub htn).elim
          · rw [← hkt, hk] at htp
            have := (freshValue_inj₂ htp).1
            refine ⟨nt, j - 2, j, ?_, by rw [hnt]; rfl, by omega, by omega, htok'⟩
            rw [hcm]; exact hcn
    · obtain rfl : s = t1 + 1 := by omega
      rcases hb1 with ⟨-, hst1⟩ | ⟨-, v1, v2, v3, v4, v5, v6, hrem⟩
      · have hs' := hst1.symm.trans hs
        obtain ⟨-, -, -, -, h5, h6⟩ := Fact.St_I.inj (LFact.user.inj (Entry.st.inj (Option.some.inj hs')))
        exact ⟨nt0, t0 - 2, t0, by rw [← h5, ← h6]; exact hnc1, by rw [hnt0]; rfl, by omega, by omega, htok0⟩
      · rw [hrem] at hs; simp at hs
  -- at `t3`: the consumed state's commitment is `sign(cm3, ~k)` for an honest token `~k`
  have h1u3 := hafter h13 hu3t he3 hu3 hf3
  obtain ⟨k, p, q, hc3, hk, hp, hq, htok⟩ := G u3 (by omega) h1u3 hf3
  have heq3 : ActionAt (build es) t3 (LAction.user (Action.Eq verify(c3, cm3, proof3) true())) :=
    (actionAt_build trace_disjoint es _ _).2 ⟨_, he3, hEq3⟩
  obtain ⟨k', hs', hp'⟩ := verify_true (heqt _ _ _ heq3)
  rw [hc3] at hs'
  rw [← (sign_inj hs').2] at hp'
  obtain ⟨ri', hri', -, -, hIc⟩ := act_inv hinv hI3
  have htokE := tokOk_later (Trace.prefix.mono_index trP q t3 (by omega)) htok
  rcases hIc rfl (fun x y hm => hres.1 x y t3 ⟨ri', hri', hm⟩) ni3 c3 nr3 proof3 nc3 rfl cm3 k hc3 _ k hp'
      htokE.2.1 htokE.2.2 with hcor | ⟨j, hj⟩
  · exact (hcorr t3 k p (Nat.le_refl _) hk hp hcor).elim
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hjt, hj⟩ := actionAt_prefix hj
    rw [← hp'] at hj
    exact ⟨j, hjt, hj⟩

end ISO_IEC9798_3_3_Modified
