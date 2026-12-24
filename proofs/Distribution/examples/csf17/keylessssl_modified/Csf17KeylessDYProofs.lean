/-
  Design document §16 (D70): the lemmas `correct_dolevyao` and `force_nonce_ordering` of
  `examples/csf17/keylessssl-modified.spthy`, proven with Bob DyLean's methodology, without
  hypotheses (as for `commitment-protocol`, `Csf17CommitmentDYProofs`).

  An agent key `k` has the label that is corrupt once `Compromise(pk(k))` is logged; nonces,
  counters and identifiers are public. The signature predicate says that a signed message
  `<'4', pkB, pkA, h(<m1, m2, m3>)>` is the server's: it logged `Session('W', <pkA, pkB>, <nc, nw>,
  scc)` for the nonces and counter in the hashed transcript. The check `Eq(verify(…), true)` is a
  restriction, so the action invariant of `Complete('C', …)` is conditional on it.

  (This proof uses its own copy of the theory. `Distribution/examples/csf17/keylessssl_modified/Csf17KeylessProofs.lean`
  proves other lemmas of the same theory, with the same generated proof setup.)
-/
import Distribution.examples.csf17.keylessssl_modified.DyLeanTheory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Keyless_SSL_Modified

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- The server sent `<'4', pkB, pkA, h(<m1, m2, m3>)>`, with its session. -/
def wSigned (m : Bytes) (tr : ExecTrace) : Prop :=
  ∀ pkB pkA x, m = ⟪pub "4", pkB, pkA, x⟫ →
    ∃ nc nw scc j, x = h(⟪⟪pub "1", pkA, pkB, nc⟫, ⟪pub "2", pkB, pkA, nc, nw⟫,
      ⟪pub "3", pkA, pkB, h(⟪⟪pub "1", pkA, pkB, nc⟫,
        ⟪pub "2", pkB, pkA, nc, nw⟫⟫), scc⟫⟫) ∧
      ActionAt tr j (LAction.user (Action.Session (pub "W") ⟪pkA, pkB⟫ ⟪nc, nw⟫ scc))

theorem wSigned_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : wSigned m tr1) : wSigned m tr2 := by
  intro pkB pkA x hm
  obtain ⟨nc, nw, scc, j, hx, hj⟩ := h pkB pkA x hm
  exact ⟨nc, nw, scc, j, hx, actionAt_later hle hj⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := wSigned m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact wSigned_later (Trace.erase.mono tr1 tr2 hle) h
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
    | .St_C _ ltkA pkB x cc => agentKey ltkA tr ∧ (∃ kB, pkB = pk(kB) ∧ agentKey kB tr) ∧
        (∀ nc, x = ⟪pub "m2", nc⟫ → nc.Publishable tr) ∧
        (∀ nc nw inj, x = ⟪pub "m4", nc, nw, inj⟫ → nc.Publishable tr ∧ nw.Publishable tr) ∧
        cc.Publishable tr
    | .St_W _ ltkB pkA x cw => agentKey ltkB tr ∧ pkA.Publishable tr ∧
        (∀ nc nw, x = ⟪pub "m3", nc, nw⟫ → nc.Publishable tr ∧ nw.Publishable tr) ∧ cw.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have hp := Bytes.Publishable.mono_fast (tr1 := tr1) (tr2 := tr2)
    cases f
    all_goals first
      | trivial
      | exact lift3 hle h
      | (obtain ⟨h1, ⟨kB, hkB, h2⟩, h3, h4, h5⟩ := h
         exact ⟨lift3 hle h1, ⟨kB, hkB, lift3 hle h2⟩, fun nc hx => hp _ hle (h3 nc hx),
           fun nc nw inj hx => (h4 nc nw inj hx).imp (hp _ hle) (hp _ hle), hp _ hle h5⟩)
      | (obtain ⟨h1, h2, h3, h4⟩ := h
         exact ⟨lift3 hle h1, hp _ hle h2, fun nc nw hx => (h3 nc nw hx).imp (hp _ hle) (hp _ hle), hp _ hle h4⟩)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Gen x => x = freshAt (tr.length - 1) ∧ 1 ≤ tr.length ∧ x.Invariant tr ∧ x.label tr = genLabel x
    | .Nonces _ nc _ => nc.Publishable tr
    | .Session _ _ d _ => ∀ nc nw, d = ⟪nc, nw⟫ → nc.Publishable tr ∧ nw.Publishable tr
    | .Complete r k d c => r = pub "C" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
        (∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "W") k d c))) ∨
        ∃ key j, ActionAt tr.erase j (LAction.user (Action.Compromise key))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsign (m k : Bytes) : sign(m, k) = node "sign" [m, k] := app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)
theorem hS (x : Bytes) : S(x) = node "S" [x] := app_free sig_known rfl (by decide)
theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)

theorem S_pub {x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : S(x).Publishable tr := by
  rw [hS]; exact node_publishable (by simp [h])

theorem h_pub {x : Bytes} {tr : ProofTrace} (h : x.Publishable tr) : h(x).Publishable tr := by
  rw [hh]; exact node_publishable (by simp [h])

theorem h_inj {a b : Bytes} (h : h(a) = h(b)) : a = b := by
  rw [hh, hh] at h; simpa using (node_inj h).2

/-- Tuples of publishable values are publishable. -/
theorem tup_pub {tr : ProofTrace} {xs : List Bytes} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Publishable tr) :
    (tuple sig xs).Publishable tr := tuple_pub hne h

/-- The hashed transcript of the fourth message. -/
def m4hash (pkA pkB nc nw scc : Bytes) : Bytes :=
  ⟪⟪pub "1", pkA, pkB, nc⟫, ⟪pub "2", pkB, pkA, nc, nw⟫,
    ⟪pub "3", pkA, pkB, h(⟪⟪pub "1", pkA, pkB, nc⟫,
      ⟪pub "2", pkB, pkA, nc, nw⟫⟫), scc⟫⟫

theorem m4hash_inj {a b nc nw scc nc' nw' scc' : Bytes} (h : m4hash a b nc nw scc = m4hash a b nc' nw' scc') :
    nc = nc' ∧ nw = nw' ∧ scc = scc' := by
  unfold m4hash at h
  have h0 := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  have e1 := tuple_inj sig_known rfl (by simp) h1
  have e2 := tuple_inj sig_known rfl (by simp) h2
  have e3 := tuple_inj sig_known rfl (by simp) h3
  simp only [List.cons.injEq, and_true, true_and] at e1 e2 e3
  exact ⟨e1, e2.2, e3.2⟩

theorem m4hash_pub {a b nc nw scc : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hnc : nc.Publishable tr) (hnw : nw.Publishable tr) (hs : scc.Publishable tr) :
    (m4hash a b nc nw scc).Publishable tr := by
  have hm1 : ⟪pub "1", a, b, nc⟫.Publishable tr := tup_pub (by simp) (by simp [pub_publishable, ha, hb, hnc])
  have hm2 : ⟪pub "2", b, a, nc, nw⟫.Publishable tr :=
    tup_pub (by simp) (by simp [pub_publishable, ha, hb, hnc, hnw])
  have h12 : ⟪⟪pub "1", a, b, nc⟫, ⟪pub "2", b, a, nc, nw⟫⟫.Publishable tr := by
    refine tup_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hm1, hm2⟩
  have hm3 : ⟪pub "3", a, b, h(⟪⟪pub "1", a, b, nc⟫,
      ⟪pub "2", b, a, nc, nw⟫⟫), scc⟫.Publishable tr := by
    refine tup_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, ha, hb, h_pub h12, hs⟩
  unfold m4hash
  refine tup_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hm1, hm2, hm3⟩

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

theorem bindC_ok : RuleInv BindState_C (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have ha := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [BindState_C])
  have hb := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [BindState_C])
  simp only [Prem.fact, stateInv_user] at ha hb
  have ha : agentKey σ.ltkA tr := ha
  have hb : agentKey σ.ltkB tr := hb
  refine ⟨by simp [eventInv_mkInstance, BindState_C, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BindState_C]⟩⟩
  intro c hc
  simp only [BindState_C, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 hle ha, ⟨σ.ltkB, rfl, lift3 hle hb⟩, fun nc hx => (pub_ne_pair hx).elim,
    fun nc nw inj hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim, pub_publishable _ _⟩⟩

theorem bindW_ok : RuleInv BindState_W (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have ha := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [BindState_W])
  have hb := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [BindState_W])
  simp only [Prem.fact, stateInv_user] at ha hb
  have ha : agentKey σ.ltkA tr := ha
  have hb : agentKey σ.ltkB tr := hb
  refine ⟨by simp [eventInv_mkInstance, BindState_W, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BindState_W]⟩⟩
  intro c hc
  simp only [BindState_W, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 hle hb, pk_pub (lift3 hle ha).1, fun nc nw hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim,
    pub_publishable _ _⟩⟩

theorem c0_ok : RuleInvF C_0 (fun _ _ => (fun x => genLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_C σ.id σ.ltkA σ.pkB (pub "m0") σ.cc))) (by simp [C_0])
  simp only [Prem.fact, stateInv_user] at h
  have h : agentKey σ.ltkA tr ∧ (∃ kB, σ.pkB = pk(kB) ∧ agentKey kB tr) ∧
      (∀ nc, pub "m0" = ⟪pub "m2", nc⟫ → nc.Publishable tr) ∧
      (∀ nc nw inj, pub "m0" = ⟪pub "m4", nc, nw, inj⟫ → nc.Publishable tr ∧ nw.Publishable tr) ∧
      σ.cc.Publishable tr := h
  obtain ⟨hA, ⟨kB, hkB, hB⟩, -, -, hcc⟩ := h
  have hf0 := hfr 0 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 1) := (hfresh 0 (by decide)).2
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hx0 ▸ Bytes.wellFormed_of_invariant _ _ hf0.1)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_0, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals try trivial
    exact ⟨hx0, by omega, hf0.1, hf0.2.1⟩
  have h0 := lift3 hle hf0
  have hnc : (fr[0]).Publishable tr' := gen_pub h0.1 h0.2.1 (actionAt_of_loggedAt hlog (by simp [C_0] <;> rfl))
  have hA' := lift3 hle hA
  have hpB : σ.pkB.Publishable tr' := by rw [hkB]; exact pk_pub (lift3 hle hB).1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [C_0, List.mem_singleton] at hc
    subst hc
    refine ⟨hA', ⟨kB, hkB, lift3 hle hB⟩, fun nc hx => ?_, fun nc nw inj hx => ?_,
      Bytes.Publishable.mono_fast _ _ _ hle hcc⟩
    · have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true, true_and] at this
      rw [← this]
      exact hnc
    · exact absurd (tuple_head hx) (pub_ne (by decide))
  · intro o ho
    simp only [C_0, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hA'.1, hpB, hnc⟩⟩

theorem w0_ok : RuleInvF W_0 (fun _ _ => (fun x => genLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_W σ.id σ.ltkB σ.pkA (pub "m1") σ.cw))) (by simp [W_0])
  have h2 := hprems (Prem.linear (LFact.In ⟪pub "1", σ.pkA, pk(σ.ltkB), σ.nc⟫)) (by simp [W_0])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkB tr ∧ σ.pkA.Publishable tr ∧
      (∀ nc nw, pub "m1" = ⟪pub "m3", nc, nw⟫ → nc.Publishable tr ∧ nw.Publishable tr) ∧
      σ.cw.Publishable tr := h1
  obtain ⟨hB, hpA, -, hcw⟩ := h1
  have hnc := tuple_args_publishable sig_known rfl h2 (by simp) σ.nc (by simp)
  have hf0 := hfr 0 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 1) := (hfresh 0 (by decide)).2
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hx0 ▸ Bytes.wellFormed_of_invariant _ _ hf0.1)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [W_0, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨hx0, by omega, hf0.1, hf0.2.1⟩
  have h0 := lift3 hle hf0
  have hnw : (fr[0]).Publishable tr' := gen_pub h0.1 h0.2.1 (actionAt_of_loggedAt hlog (by simp [W_0] <;> rfl))
  have hB' := lift3 hle hB
  have hpA' := Bytes.Publishable.mono_fast _ _ _ hle hpA
  have hnc' := Bytes.Publishable.mono_fast _ _ _ hle hnc
  have hm2 : ⟪pub "2", pk(σ.ltkB), σ.pkA, σ.nc, fr[0]⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hB'.1, hpA', hnc', hnw⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [W_0, List.mem_singleton] at hc
    subst hc
    refine ⟨hB', hpA', fun nc nw hx => ?_, Bytes.Publishable.mono_fast _ _ _ hle hcw⟩
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨hnc', hnw⟩
  · intro o ho
    simp only [W_0, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm2, ?_⟩
    rw [hsign]
    refine sign_publishable hm2.1 hB'.1 (.inl fun pkB pkA x hm => ?_)
    exact absurd (tuple_head hm) (pub_ne (by decide))⟩

theorem c1_ok : RuleInv C_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_C σ.id σ.ltkA σ.pkB ⟪pub "m2", σ.nc⟫ σ.cc))) (by simp [C_1])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nc, σ.nw⟫,
    σ.sig⟫)) (by simp [C_1])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkA tr ∧ (∃ kB, σ.pkB = pk(kB) ∧ agentKey kB tr) ∧
      (∀ nc, ⟪pub "m2", σ.nc⟫ = ⟪pub "m2", nc⟫ → nc.Publishable tr) ∧
      (∀ nc nw inj, ⟪pub "m2", σ.nc⟫ = ⟪pub "m4", nc, nw, inj⟫ → nc.Publishable tr ∧
        nw.Publishable tr) ∧ σ.cc.Publishable tr := h1
  obtain ⟨hA, ⟨kB, hkB, hB⟩, hn, -, hcc⟩ := h1
  have hm2 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nc, σ.nw⟫ (by simp)
  have hnw := tuple_args_publishable sig_known rfl hm2 (by simp) σ.nw (by simp)
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact hn σ.nc rfl
  have hA' := lift3 hle hA
  have hpB : σ.pkB.Publishable tr' := by rw [hkB]; exact pk_pub (lift3 hle hB).1
  have hnc' := Bytes.Publishable.mono_fast _ _ _ hle (hn σ.nc rfl)
  have hnw' := Bytes.Publishable.mono_fast _ _ _ hle hnw
  have hcc' := Bytes.Publishable.mono_fast _ _ _ hle hcc
  have hm1 : ⟪pub "1", pk(σ.ltkA), σ.pkB, σ.nc⟫.Publishable tr' :=
    tup_pub (by simp) (by simp [pub_publishable, pk_pub hA'.1, hpB, hnc'])
  have hm2' : ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nc, σ.nw⟫.Publishable tr' :=
    tup_pub (by simp) (by simp [pub_publishable, pk_pub hA'.1, hpB, hnc', hnw'])
  have hm3 : ⟪pub "3", pk(σ.ltkA), σ.pkB,
      h(⟪⟪pub "1", pk(σ.ltkA), σ.pkB, σ.nc⟫,
        ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nc, σ.nw⟫⟫), S(σ.cc)⟫.Publishable tr' := by
    refine tup_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hA'.1, hpB, h_pub (tup_pub (by simp) (by simp [hm1, hm2'])), S_pub hcc'⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [C_1, List.mem_singleton] at hc
    subst hc
    refine ⟨hA', ⟨kB, hkB, lift3 hle hB⟩, fun nc hx => ?_, fun nc nw inj hx => ?_, S_pub hcc'⟩
    · exact absurd (tuple_head hx) (pub_ne (by decide))
    · have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl, -⟩ := this
      exact ⟨hnc', hnw'⟩
  · intro o ho
    simp only [C_1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm3, ?_⟩
    rw [hsign]
    refine sign_publishable hm3.1 hA'.1 (.inl fun pkB pkA x hm => ?_)
    exact absurd (tuple_head hm) (pub_ne (by decide))⟩

theorem wdetect_ok : RuleInv W_detect (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_W σ.id σ.ltkB σ.pkA ⟪pub "m3", σ.nc, σ.nw⟫ σ.cw)))
    (by simp [W_detect])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : agentKey σ.ltkB tr ∧ σ.pkA.Publishable tr ∧
      (∀ nc nw, ⟪pub "m3", σ.nc, σ.nw⟫ = ⟪pub "m3", nc, nw⟫ → nc.Publishable tr ∧
        nw.Publishable tr) ∧ σ.cw.Publishable tr := h1
  obtain ⟨-, -, hn, -⟩ := h1
  refine ⟨?_, fun _ _ _ _ => ⟨?_, by simp [W_detect]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact fun nc nw hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact hn _ _ rfl
  intro c hc
  simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> trivial⟩

theorem wsession_ok : RuleInv W_session (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_W σ.id σ.ltkB σ.pkA ⟪pub "m3", σ.nc, σ.nw⟫ σ.cw)))
    (by simp [W_session])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "3", σ.pkA, pk(σ.ltkB),
    h(⟪⟪pub "1", σ.pkA, pk(σ.ltkB), σ.nc⟫,
      ⟪pub "2", pk(σ.ltkB), σ.pkA, σ.nc, σ.nw⟫⟫), σ.scc⟫, σ.sig⟫)) (by simp [W_session])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkB tr ∧ σ.pkA.Publishable tr ∧
      (∀ nc nw, ⟪pub "m3", σ.nc, σ.nw⟫ = ⟪pub "m3", nc, nw⟫ → nc.Publishable tr ∧
        nw.Publishable tr) ∧ σ.cw.Publishable tr := h1
  obtain ⟨hB, hpA, hn, -⟩ := h1
  obtain ⟨hnc, hnw⟩ := hn σ.nc σ.nw rfl
  have hm3 := tuple_args_publishable sig_known rfl h2 (by simp) _ List.mem_cons_self
  have hscc := tuple_args_publishable sig_known rfl hm3 (by simp) σ.scc (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [W_session, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact fun nc nw hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact ⟨hnc, hnw⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hB' := lift3 hle hB
  have hpA' := Bytes.Publishable.mono_fast _ _ _ hle hpA
  have hx : h(m4hash σ.pkA pk(σ.ltkB) σ.nc σ.nw σ.scc).Publishable tr' :=
    h_pub (m4hash_pub hpA' (pk_pub hB'.1) (Bytes.Publishable.mono_fast _ _ _ hle hnc)
      (Bytes.Publishable.mono_fast _ _ _ hle hnw) (Bytes.Publishable.mono_fast _ _ _ hle hscc))
  have hm4 : ⟪pub "4", pk(σ.ltkB), σ.pkA,
      h(m4hash σ.pkA pk(σ.ltkB) σ.nc σ.nw σ.scc)⟫.Publishable tr' :=
    tup_pub (by simp) (by simp [pub_publishable, pk_pub hB'.1, hpA', hx])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [W_session, List.mem_singleton] at hc
    subst hc
    exact ⟨hB', hpA', fun nc nw hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim,
      Bytes.Publishable.mono_fast _ _ _ hle hscc⟩
  · intro o ho
    simp only [W_session, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm4, ?_⟩
    rw [hsign]
    refine sign_publishable hm4.1 hB'.1 (.inl fun pkB pkA x hm => ?_)
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨σ.nc, σ.nw, σ.scc, j, rfl, hj _ (by simp [W_session])⟩⟩

theorem c2_ok : RuleInv C_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_C σ.id σ.ltkA σ.pkB ⟪pub "m4", σ.nc, σ.nw, σ.inj⟫
    σ.scc))) (by simp [C_2])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "4", σ.pkB, pk(σ.ltkA),
    h(m4hash pk(σ.ltkA) σ.pkB σ.nc σ.nw σ.scc)⟫, σ.sig⟫)) (by simp [C_2, m4hash])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkA tr ∧ (∃ kB, σ.pkB = pk(kB) ∧ agentKey kB tr) ∧
      (∀ nc, ⟪pub "m4", σ.nc, σ.nw, σ.inj⟫ = ⟪pub "m2", nc⟫ → nc.Publishable tr) ∧
      (∀ nc nw inj, ⟪pub "m4", σ.nc, σ.nw, σ.inj⟫ = ⟪pub "m4", nc, nw, inj⟫ →
        nc.Publishable tr ∧ nw.Publishable tr) ∧ σ.scc.Publishable tr := h1
  obtain ⟨hA, ⟨kB, hkB, hB⟩, -, hm4, hscc⟩ := h1
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [C_2]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    rotate_left
    · exact fun nc nw hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact hm4 _ _ _ rfl
    intro _ heq
    have e1 := heq verify(σ.sig, ⟪pub "4", σ.pkB, pk(σ.ltkA),
      h(m4hash pk(σ.ltkA) σ.pkB σ.nc σ.nw σ.scc)⟫, σ.pkB) true()
      (by simp [C_2, m4hash])
    obtain ⟨k, hs, hp⟩ := verify_true e1
    rw [hkB] at hp
    obtain rfl := pk_inj hp
    rw [hs, hsign] at hsg
    rcases sign_inv hsg with hsp | hkp
    · obtain ⟨nc', nw', scc', j, hx, hj⟩ := hsp _ _ _ rfl
      have := m4hash_inj (h_inj hx)
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact .inl ⟨j, hj⟩
    · right
      have hc := corrupt_of_canFlow hkp.2
      rw [hB.2.1] at hc
      obtain ⟨j, hj⟩ := hc
      exact ⟨_, j, hj⟩
  intro c hc
  simp only [C_2, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 hle hA, ⟨kB, hkB, lift3 hle hB⟩, fun nc hx => (pub_ne_pair hx).elim,
    fun nc nw inj hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim,
    Bytes.Publishable.mono_fast _ _ _ hle hscc⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, compromise_ok.toF⟩
  · exact ⟨_, bindC_ok.toF⟩
  · exact ⟨_, bindW_ok.toF⟩
  · exact ⟨_, c0_ok⟩
  · exact ⟨_, w0_ok⟩
  · exact ⟨_, c1_ok.toF⟩
  · exact ⟨_, wdetect_ok.toF⟩
  · exact ⟨_, wsession_ok.toF⟩
  · exact ⟨_, c2_ok.toF⟩

/-! ## The lemma -/

/-- **`correct_dolevyao`**, proven with Bob DyLean's methodology: without compromised keys, the
    server's signature on `m4` is honest, so the server logged the session of the hashed
    transcript before. -/
theorem correct_dolevyao_proof : correct_dolevyao := by
  intro tr h _ hres pks nonces c t1 ⟨hs, hnc⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hC⟩ := act_inv hinv hs
  rcases hC rfl (fun x y hm => hres.1 x y t1 ⟨ri, hri, hm⟩) with ⟨j, hj⟩ | ⟨k, j, hj⟩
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
  refine ⟨fun role pks nc nw c i j ⟨hs, hg⟩ => ?_, fun role pks nc nw c i j ⟨hs, hg⟩ => ?_,
    fun id nc nw i j ⟨hn, hg⟩ => ?_⟩
  · obtain ⟨_, _, _, hd⟩ := act_inv hinv hs
    exact gen_before hinv (hd nc nw rfl).1 hg
  · obtain ⟨_, _, _, hd⟩ := act_inv hinv hs
    exact gen_before hinv (hd nc nw rfl).2 hg
  · obtain ⟨_, _, _, hp⟩ := act_inv hinv hn
    exact gen_before hinv hp hg

end Keyless_SSL_Modified
