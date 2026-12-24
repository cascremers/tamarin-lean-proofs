/-
  Design document §16 (D70): `detect_sound` of `examples/csf17/keylessssl-modified.spthy`, as
  for `counter-protocol` (`CounterProtocolDetectProofs`), combining Bob DyLean's labels with the
  origin lemmas and `Linear`, without hypotheses. Here the server `W` detects and the client `C`
  signs its counter: the signature predicate also covers the client's `m3` (a signed
  `<'3', pkA, pkB, h(<m1, m2>), scc>` has `Nonces(id, nc, nw)` and `Begin('C', <pkA, pkB>, scc)` at
  one step `C_1`), the server's session names that step or a compromise of the client's key, and
  the client's `Complete` names the server's session or a compromise of the server's key. The
  counters of both chains are `S^n('0')` and never decrease; the client's step `C_1` that the
  server's check names consumed the server's counter, so `scc = S(cw)`, against `InEq(scc, S(cw))`.
-/
import Distribution.examples.csf17.keylessssl_modified.LaterMisuseTheory
import TamarinDyLean.ProtocolProofs.TraceInvU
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
      ActionAt tr j (LAction.user (Action.Session (pub "W") ⟪pkA, pkB⟫ ⟪nc, nw⟫ scc)) ∧
      ∃ id, ActionAt tr j (LAction.user (Action.Completed id))

theorem wSigned_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : wSigned m tr1) : wSigned m tr2 := by
  intro pkB pkA x hm
  obtain ⟨nc, nw, scc, j, hx, hj, id, hc⟩ := h pkB pkA x hm
  exact ⟨nc, nw, scc, j, hx, actionAt_later hle hj, id, actionAt_later hle hc⟩

/-- The client sent `<'3', pkA, pkB, h(<m1, m2>), scc>` (its step `C_1`). -/
def cSigned (m : Bytes) (tr : ExecTrace) : Prop :=
  ∀ pkA pkB nc nw scc, m = ⟪pub "3", pkA, pkB, h(⟪⟪pub "1", pkA, pkB, nc⟫,
      ⟪pub "2", pkB, pkA, nc, nw⟫⟫), scc⟫ →
    ∃ j id, ActionAt tr j (LAction.user (Action.Nonces id nc nw)) ∧
      ActionAt tr j (LAction.user (Action.Begin (pub "C") ⟪pkA, pkB⟫ scc))

theorem cSigned_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : cSigned m tr1) : cSigned m tr2 := by
  intro pkA pkB nc nw scc hm
  obtain ⟨j, id, h1, h2⟩ := h pkA pkB nc nw scc hm
  exact ⟨j, id, actionAt_later hle h1, actionAt_later hle h2⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := wSigned m tr.erase ∧ cSigned m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact ⟨wSigned_later (Trace.erase.mono tr1 tr2 hle) h.1, cSigned_later (Trace.erase.mono tr1 tr2 hle) h.2⟩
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
    | .St_C _ ltkA pkB x cc => agentKey ltkA tr ∧ (∃ kB, pkB = pk(kB) ∧ agentKey kB tr) ∧
        (∀ nc, x = ⟪pub "m2", nc⟫ → nc.Publishable tr) ∧
        (∀ nc nw inj, x = ⟪pub "m4", nc, nw, inj⟫ → nc.Publishable tr ∧ nw.Publishable tr) ∧
        cc.Publishable tr
    | .St_W _ ltkB pkA x cw => agentKey ltkB tr ∧ (∃ kA, pkA = pk(kA) ∧ agentKey kA tr) ∧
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
      | (obtain ⟨h1, ⟨kA, hkA, h2⟩, h3, h4⟩ := h
         exact ⟨lift3 hle h1, ⟨kA, hkA, lift3 hle h2⟩, fun nc nw hx => (h3 nc nw hx).imp (hp _ hle) (hp _ hle),
           hp _ hle h4⟩)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Nonces _ nc nw => nc.Publishable tr ∧ nw.Publishable tr
    | .Session r k d c => (∀ nc nw, d = ⟪nc, nw⟫ → nc.Publishable tr ∧ nw.Publishable tr) ∧
        (r = pub "W" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) → ∀ nc nw, d = ⟪nc, nw⟫ →
          (∃ j id, ActionAt tr.erase j (LAction.user (Action.Nonces id nc nw)) ∧
            ActionAt tr.erase j (LAction.user (Action.Begin (pub "C") k c))) ∨
          ∃ pkA pkB j, k = ⟪pkA, pkB⟫ ∧ ActionAt tr.erase j (LAction.user (Action.Compromise pkA)))
    | .Complete r k d c => r = pub "C" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
        (∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "W") k d c)) ∧
          ∃ id, ActionAt tr.erase j (LAction.user (Action.Completed id))) ∨
        ∃ pkA pkB j, k = ⟪pkA, pkB⟫ ∧ ActionAt tr.erase j (LAction.user (Action.Compromise pkB))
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

/-- The server's check of the client's signature on `m3`: the client's step `C_1` logged `Nonces`
    and `Begin`, unless the client's key is compromised. -/
theorem session_W_ok {tr : ProofTrace} {ltkB pkA nc nw scc sg : Bytes} (hsg : sg.Publishable tr)
    (hpA : ∃ kA, pkA = pk(kA) ∧ agentKey kA tr)
    (e1 : verify(sg, ⟪pub "3", pkA, pk(ltkB),
      h(⟪⟪pub "1", pkA, pk(ltkB), nc⟫,
        ⟪pub "2", pk(ltkB), pkA, nc, nw⟫⟫), scc⟫, pkA) = true()) :
    (∃ j id, ActionAt tr.erase j (LAction.user (Action.Nonces id nc nw)) ∧
      ActionAt tr.erase j (LAction.user (Action.Begin (pub "C") ⟪pkA, pk(ltkB)⟫ scc))) ∨
    ∃ pkA' pkB j, ⟪pkA, pk(ltkB)⟫ = ⟪pkA', pkB⟫ ∧
      ActionAt tr.erase j (LAction.user (Action.Compromise pkA')) := by
  obtain ⟨kA, hkA, hA⟩ := hpA
  obtain ⟨k, hs, hp⟩ := verify_true e1
  rw [hkA] at hp
  obtain rfl := pk_inj hp
  rw [hs, hsign] at hsg
  rcases sign_inv hsg with hsp | hkp
  · exact .inl (hsp.2 _ _ _ _ _ rfl)
  · right
    have hc := corrupt_of_canFlow hkp.2
    rw [hA.2.1] at hc
    obtain ⟨j, hj⟩ := hc
    exact ⟨_, _, j, rfl, by rw [hkA]; exact hj⟩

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
  exact ⟨lift3 hle hb, ⟨σ.ltkA, rfl, lift3 hle ha⟩,
    fun nc nw hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim, pub_publishable _ _⟩⟩

theorem c0_ok : RuleInvF C_0 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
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
    all_goals trivial
  have h0 := lift3 hle hf0
  have hnc : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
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

theorem w0_ok : RuleInvF W_0 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_W σ.id σ.ltkB σ.pkA (pub "m1") σ.cw))) (by simp [W_0])
  have h2 := hprems (Prem.linear (LFact.In ⟪pub "1", σ.pkA, pk(σ.ltkB), σ.nc⟫)) (by simp [W_0])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkB tr ∧ (∃ kA, σ.pkA = pk(kA) ∧ agentKey kA tr) ∧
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
    all_goals first | trivial | exact ⟨hnc, pub_label hf0.1 hf0.2.1⟩
  have h0 := lift3 hle hf0
  have hnw : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
  have hB' := lift3 hle hB
  have hpA' := pkKey_pub (pkKey_later hle hpA)
  have hnc' := Bytes.Publishable.mono_fast _ _ _ hle hnc
  have hm2 : ⟪pub "2", pk(σ.ltkB), σ.pkA, σ.nc, fr[0]⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hB'.1, hpA', hnc', hnw⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [W_0, List.mem_singleton] at hc
    subst hc
    refine ⟨hB', pkKey_later hle hpA, fun nc nw hx => ?_, Bytes.Publishable.mono_fast _ _ _ hle hcw⟩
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
    exact sign_publishable hm2.1 hB'.1 (.inl ⟨fun pkB pkA x hm => absurd (tuple_head hm) (pub_ne (by decide)),
      fun pkA pkB nc nw scc hm => absurd (tuple_head hm) (pub_ne (by decide))⟩)⟩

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
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨hn σ.nc rfl, hnw⟩
  obtain ⟨jl, hj⟩ := actionsAt_of_logged hlog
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
    refine sign_publishable hm3.1 hA'.1 (.inl ⟨fun pkB pkA x hm => absurd (tuple_head hm) (pub_ne (by decide)),
      fun pkA pkB nc nw scc hm => ?_⟩)
    have l := tuple_inj sig_known rfl (by simp) hm
    have e1 := congrArg (fun l => l[1]?) l
    have e2 := congrArg (fun l => l[2]?) l
    have e3 := congrArg (fun l => l[3]?) l
    have e4 := congrArg (fun l => l[4]?) l
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e1 e2 e3 e4
    subst e1 e2 e4
    have l2 := tuple_inj sig_known rfl (by simp) (h_inj e3)
    have hA2 := (List.cons.inj (List.cons.inj l2).2).1
    have l3 := tuple_inj sig_known rfl (by simp) hA2
    have f3 := congrArg (fun l => l[3]?) l3
    have f4 := congrArg (fun l => l[4]?) l3
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at f3 f4
    subst f3 f4
    exact ⟨jl, σ.id, hj _ (by simp [C_1] <;> rfl), hj _ (by simp [C_1] <;> rfl)⟩⟩

theorem wdetect_ok : RuleInv W_detect (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_W σ.id σ.ltkB σ.pkA ⟪pub "m3", σ.nc, σ.nw⟫ σ.cw)))
    (by simp [W_detect])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "3", σ.pkA, pk(σ.ltkB),
    h(⟪⟪pub "1", σ.pkA, pk(σ.ltkB), σ.nc⟫,
      ⟪pub "2", pk(σ.ltkB), σ.pkA, σ.nc, σ.nw⟫⟫), σ.scc⟫, σ.sig⟫)) (by simp [W_detect])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkB tr ∧ (∃ kA, σ.pkA = pk(kA) ∧ agentKey kA tr) ∧
      (∀ nc nw, ⟪pub "m3", σ.nc, σ.nw⟫ = ⟪pub "m3", nc, nw⟫ → nc.Publishable tr ∧
        nw.Publishable tr) ∧ σ.cw.Publishable tr := h1
  obtain ⟨-, hpA, hn, -⟩ := h1
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
  refine ⟨?_, fun _ _ _ _ => ⟨?_, by simp [W_detect]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | exact ⟨fun nc nw hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact hn _ _ rfl,
          fun _ heq nc nw hd => by
            obtain ⟨rfl, rfl⟩ := pair_inj' hd
            exact session_W_ok hsg hpA (heq _ _ (by simp [W_detect]))⟩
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
  have h1 : agentKey σ.ltkB tr ∧ (∃ kA, σ.pkA = pk(kA) ∧ agentKey kA tr) ∧
      (∀ nc nw, ⟪pub "m3", σ.nc, σ.nw⟫ = ⟪pub "m3", nc, nw⟫ → nc.Publishable tr ∧
        nw.Publishable tr) ∧ σ.cw.Publishable tr := h1
  obtain ⟨hB, hpA, hn, -⟩ := h1
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
  obtain ⟨hnc, hnw⟩ := hn σ.nc σ.nw rfl
  have hm3 := tuple_args_publishable sig_known rfl h2 (by simp) _ List.mem_cons_self
  have hscc := tuple_args_publishable sig_known rfl hm3 (by simp) σ.scc (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [W_session, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | exact ⟨fun nc nw hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact ⟨hnc, hnw⟩,
          fun _ heq nc nw hd => by
            obtain ⟨rfl, rfl⟩ := pair_inj' hd
            exact session_W_ok hsg hpA (heq _ _ (by simp [W_session]))⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hB' := lift3 hle hB
  have hpA' := pkKey_pub (pkKey_later hle hpA)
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
    exact ⟨hB', pkKey_later hle hpA, fun nc nw hx => (pub_ne_pair (by simpa only [tuple] using hx)).elim,
      Bytes.Publishable.mono_fast _ _ _ hle hscc⟩
  · intro o ho
    simp only [W_session, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm4, ?_⟩
    rw [hsign]
    refine sign_publishable hm4.1 hB'.1 (.inl ⟨fun pkB pkA x hm => ?_,
      fun pkA pkB nc nw scc hm => absurd (tuple_head hm) (pub_ne (by decide))⟩)
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨σ.nc, σ.nw, σ.scc, j, rfl, hj _ (by simp [W_session]), σ.id, hj _ (by simp [W_session])⟩⟩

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
    · exact ⟨fun nc nw hx => by obtain ⟨rfl, rfl⟩ := pair_inj' hx; exact hm4 _ _ _ rfl,
        fun h => absurd h (pub_ne (by decide))⟩
    intro _ heq
    have e1 := heq verify(σ.sig, ⟪pub "4", σ.pkB, pk(σ.ltkA),
      h(m4hash pk(σ.ltkA) σ.pkB σ.nc σ.nw σ.scc)⟫, σ.pkB) true()
      (by simp [C_2, m4hash])
    obtain ⟨k, hs, hp⟩ := verify_true e1
    rw [hkB] at hp
    obtain rfl := pk_inj hp
    rw [hs, hsign] at hsg
    rcases sign_inv hsg with hsp | hkp
    · obtain ⟨nc', nw', scc', j, hx, hj, id', hcm⟩ := hsp.1 _ _ _ rfl
      have := m4hash_inj (h_inj hx)
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact .inl ⟨j, hj, id', hcm⟩
    · right
      have hc := corrupt_of_canFlow hkp.2
      rw [hB.2.1] at hc
      obtain ⟨j, hj⟩ := hc
      exact ⟨pk(σ.ltkA), σ.pkB, j, rfl, by rw [hkB]; exact hj⟩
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

theorem pub_ne_quad {s : String} {a b c d : Bytes} (h : pub s = ⟪a, b, c, d⟫) : False :=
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

/-- How a stored server state was made (keys kept along the chain). -/
theorem stW_prod2 (hes : ReachableE rules es) {s : Nat} {id a b ph c : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.St_W id a b ph c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_W σ hs ∧ s = pre.length + 2 ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkB ∧ b = pk(σ.ltkA) ∧ ph = pub "m1" ∧ c = pub "0") ∨
    (∃ e u ri ph0 c0, es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧ u < e ∧ s = e + 1 ∧
      es[u]? = some (.st (.user (Fact.St_W id a b ph0 c0))) ∧
      ((ph0 = pub "m1" ∧ c = c0 ∧ ∃ p nc, e = p + 1 ∧ ph = ⟪pub "m3", nc, freshValue p 32⟫) ∨
       (∃ nc nw, ph0 = ⟪pub "m3", nc, nw⟫ ∧ ph = pub "m1" ∧
         ActionAt (build es) e (LAction.user (Action.Session (pub "W") ⟪b, pk(a)⟫
           ⟪nc, nw⟫ c)) ∧
         ActionAt (build es) e (LAction.user (Action.Eq c S(c0)))))) := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_W, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      exact .inl ⟨pre, σ, hs', hstep, rfl, h1.symm.trans (fv0 _ (by decide)), h2.symm, h3.symm, h4.symm, h5.symm⟩
  · simp only [W_0, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3, h5] at hfu
      refine .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [W_0]; omega, rfl, hfu,
        .inl ⟨rfl, rfl, pre.length, σ.nc, rfl, ?_⟩⟩
      (rw [← h4]; try dsimp only [W_0.m1, W_0.m2, W_0.nw, W_0.pkB]; rw [freshVec_get _ _ 0 (by decide)])
      try rfl
  · simp only [W_session, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      refine .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [W_session]; omega, rfl, hfu,
        .inr ⟨σ.nc, σ.nw, rfl, h4.symm, ?_, ?_⟩⟩
      · rw [← h2, ← h3, ← h5]; exact act_of_step hstep (by simp [W_session])
      · rw [← h5]; exact act_of_step hstep (by simp [W_session])

/-- How a stored client state was made (keys kept along the chain). -/
theorem stC_prod2 (hes : ReachableE rules es) {s : Nat} {id a b ph c : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.St_C id a b ph c)))) :
    (∃ pre σ hs, StepAt rules es pre BindState_C σ hs ∧ s = pre.length + 2 ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) ∧ ph = pub "m0" ∧ c = pub "0") ∨
    (∃ e u ri ph0 c0, es[e]? = some (.ev ri) ∧ u ∈ ri.linear ∧ u < e ∧ s = e + 1 ∧
      es[u]? = some (.st (.user (Fact.St_C id a b ph0 c0))) ∧
      ((ph0 = pub "m0" ∧ c = c0 ∧ ∃ nc, ph = ⟪pub "m2", nc⟫) ∨
       ((∃ nc, ph0 = ⟪pub "m2", nc⟫) ∧ c = S(c0) ∧
         ∃ nc nw inj, ph = ⟪pub "m4", nc, nw, inj⟫) ∨
       ((∃ nc nw inj, ph0 = ⟪pub "m4", nc, nw, inj⟫) ∧ ph = pub "m0" ∧ c = c0 ∧
         ∃ nc nw, ActionAt (build es) e (LAction.user (Action.Complete (pub "C") ⟪pk(a), b⟫
           ⟪nc, nw⟫ c0))))) := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_C, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      exact .inl ⟨pre, σ, hs', hstep, rfl, h1.symm.trans (fv0 _ (by decide)), h2.symm, h3.symm, h4.symm, h5.symm⟩
  · simp only [C_0, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3, h5] at hfu
      exact .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [C_0]; omega, rfl, hfu, .inl ⟨rfl, rfl, _, h4.symm⟩⟩
  · simp only [C_1, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3] at hfu
      exact .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [C_1]; omega, rfl, hfu,
        .inr (.inl ⟨⟨_, rfl⟩, h5.symm, _, _, _, h4.symm⟩)⟩
  · simp only [C_2, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf
      obtain ⟨u, hu, hlt, hfu⟩ := prem_first hstep rfl rfl
      simp only [Prem.fact] at hfu
      rw [h1, h2, h3, h5] at hfu
      refine .inr ⟨_, u, _, _, _, hstep.event, hu, by simp only [C_2]; omega, rfl, hfu,
        .inr (.inr ⟨⟨_, _, _, rfl⟩, h4.symm, rfl, σ.nc, σ.nw, ?_⟩)⟩
      rw [← h2, ← h3, ← h5]; exact act_of_step hstep (by simp [C_2])

theorem stW_cnt (hes : ReachableE rules es) (heqt : ∀ x y i, ActionAt (build es) i (LAction.user (Action.Eq x y)) → x = y) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_W id a b ph c))) → ∃ n, c = Sn n := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stW_prod2 hes hs with ⟨-, -, -, -, -, -, -, -, -, hc⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, hk⟩
  · exact ⟨0, hc⟩
  · obtain ⟨n, hn⟩ := ih u (by omega) hfu
    rcases hk with ⟨-, hc, -⟩ | ⟨-, -, -, -, -, heq⟩
    · exact ⟨n, hc.trans hn⟩
    · exact ⟨n + 1, by rw [heqt _ _ _ heq, hn]; rfl⟩

theorem stC_cnt (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_C id a b ph c))) → ∃ n, c = Sn n := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stC_prod2 hes hs with ⟨-, -, -, -, -, -, -, -, -, hc⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, hk⟩
  · exact ⟨0, hc⟩
  · obtain ⟨n, hn⟩ := ih u (by omega) hfu
    rcases hk with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, -, hc, -⟩
    · exact ⟨n, hc.trans hn⟩
    · exact ⟨n + 1, by rw [hc, hn]; rfl⟩
    · exact ⟨n, hc.trans hn⟩

theorem rootW (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_W id a b ph c))) →
    ∃ pre σ hs, StepAt rules es pre BindState_W σ hs ∧ pre.length + 2 ≤ s ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkB ∧ b = pk(σ.ltkA) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stW_prod2 hes hs with ⟨pre, σ, hs', hst, rfl, h1, h2, h3, -, -⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, -⟩
  · exact ⟨pre, σ, hs', hst, Nat.le_refl _, h1, h2, h3⟩
  · obtain ⟨pre, σ, hs', hst, hle, h1, h2, h3⟩ := ih u (by omega) hfu
    exact ⟨pre, σ, hs', hst, by omega, h1, h2, h3⟩

theorem rootC (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph c : Bytes},
    es[s]? = some (.st (.user (Fact.St_C id a b ph c))) →
    ∃ pre σ hs, StepAt rules es pre BindState_C σ hs ∧ pre.length + 2 ≤ s ∧ id = freshValue pre.length 32 ∧
      a = σ.ltkA ∧ b = pk(σ.ltkB) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph c hs
  rcases stC_prod2 hes hs with ⟨pre, σ, hs', hst, rfl, h1, h2, h3, -, -⟩ | ⟨e, u, ri, ph0, c0, -, -, hue, rfl, hfu, -⟩
  · exact ⟨pre, σ, hs', hst, Nat.le_refl _, h1, h2, h3⟩
  · obtain ⟨pre, σ, hs', hst, hle, h1, h2, h3⟩ := ih u (by omega) hfu
    exact ⟨pre, σ, hs', hst, by omega, h1, h2, h3⟩

theorem no_overlapW (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_W id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_W id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ t1 ∈ ri.linear ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stW_prod2 hes ht2 with ⟨pre, σ, hs, hst, rfl, hid, -, -, -, -⟩ | ⟨e, u, ri, ph0, c0, he, hu, hue, rfl, hfu, -⟩
  · obtain ⟨pre', σ', hs', hst', hle, hid', -, -⟩ := rootW hes t1 ht1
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

theorem afterW (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 u1 u2 : Nat} {r1 r2 : RuleInstance Action}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}
    (he1 : es[e1]? = some (.ev r1)) (hu1 : u1 ∈ r1.linear) (hu1e : u1 < e1)
    (hf1 : es[u1]? = some (.st (.user (Fact.St_W id a1 b1 p1 c1))))
    (he2 : es[e2]? = some (.ev r2)) (hu2 : u2 ∈ r2.linear)
    (hf2 : es[u2]? = some (.st (.user (Fact.St_W id a2 b2 p2 c2)))) (h12 : e1 < e2) : e1 < u2 := by
  rcases Nat.lt_trichotomy u2 u1 with h | h | h
  · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapW hes hl u1 h hf2 hf1
    have := same_consumer hl hc he2 huc hu2
    omega
  · subst h
    have := same_consumer hl he1 he2 hu1 hu2
    omega
  · rcases Nat.lt_or_ge e1 u2 with h' | h'
    · exact h'
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapW hes hl u2 h hf1 hf2
      have := same_consumer hl hc he1 huc hu1
      omega

/-- The counter of a session never decreases along its chain. -/
theorem W_after (hes : ReachableE rules es) (hl : LinearE es) (heqt : ∀ x y i, ActionAt (build es) i (LAction.user (Action.Eq x y)) → x = y) : ∀ s : Nat, ∀ {x ux : Nat}
    {rx : RuleInstance Action} {id a0 b0 p0 c0 a b ph c : Bytes}, es[x]? = some (.ev rx) → ux ∈ rx.linear → ux < x →
    es[ux]? = some (.st (.user (Fact.St_W id a0 b0 p0 c0))) → x < s →
    es[s]? = some (.st (.user (Fact.St_W id a b ph c))) →
    ∃ a1 b1 p1 n m, es[x + 1]? = some (.st (.user (Fact.St_W id a1 b1 p1 (Sn n)))) ∧ c = Sn m ∧ n ≤ m := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro x ux rx id a0 b0 p0 c0 a b ph c hx hux huxx hfx hxs hs
  rcases stW_prod2 hes hs with ⟨pre, σ, hs', hst, hsp, hid, -, -, -, -⟩ | ⟨e, u, ri, ph1, c1, he, hu, hue, hse, hfu, hk⟩
  · obtain ⟨pre', σ', hs'', hst', hle', hid', -, -⟩ := rootW hes ux hfx
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · obtain ⟨m, hm⟩ := stW_cnt hes heqt s hs
    rcases Nat.lt_trichotomy u ux with h | h | h
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapW hes hl ux h hfu hfx
      have := same_consumer hl hc he huc hu
      omega
    · subst h
      have := same_consumer hl he hx hu hux
      refine ⟨a, b, ph, m, m, ?_, hm, Nat.le_refl _⟩
      rw [show x + 1 = s by omega, ← hm]; exact hs
    · rcases Nat.lt_or_ge x u with hxu | hxu
      · obtain ⟨a1, b1, p1, n, m', h1, hm', hnm⟩ := ih u (by omega) hx hux huxx hfx hxu hfu
        refine ⟨a1, b1, p1, n, m, h1, hm, ?_⟩
        rcases hk with ⟨-, hcc, -⟩ | ⟨-, -, -, -, -, heq⟩
        · rw [hcc, hm'] at hm; have := Sn_inj hm; omega
        · rw [heqt _ _ _ heq, hm'] at hm; have := Sn_inj (show Sn (m' + 1) = Sn m from hm); omega
      · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapW hes hl u h hfx hfu
        have := same_consumer hl hc hx huc hux
        omega

/-- States of one role with the same keys belong to one session (`pairings_unique`). -/
theorem same_idW (hes : ReachableE rules es)
    (hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j)
    {u0 u2 : Nat} {id0 id2 a b p0 c0 p2 c2 : Bytes}
    (h0 : es[u0]? = some (.st (.user (Fact.St_W id0 a b p0 c0))))
    (h2 : es[u2]? = some (.st (.user (Fact.St_W id2 a b p2 c2)))) : id0 = id2 := by
  obtain ⟨q0, σ0, hs0, hst0, -, hid0, ha0, hb0⟩ := rootW hes u0 h0
  obtain ⟨q2, σ2, hs2, hst2, -, hid2, ha2, hb2⟩ := rootW hes u2 h2
  have hk := pk_inj (hb0.symm.trans hb2)
  have hP0 := act_of_step hst0 (a := Action.Paired (freshVec q0.length BindState_W.nFresh)[0] (pub "W") σ0.ltkA σ0.ltkB)
    (by simp [BindState_W])
  have hP2 := act_of_step hst2 (a := Action.Paired (freshVec q2.length BindState_W.nFresh)[0] (pub "W") σ2.ltkA σ2.ltkB)
    (by simp [BindState_W])
  rw [← ha2, ha0, ← hk] at hP2
  have := hpu _ _ _ _ _ _ _ ⟨hP0, hP2⟩
  have hq : q0.length = q2.length := by simp only [BindState_W] at this; omega
  rw [hid0, hid2, hq]

theorem no_overlapC (hes : ReachableE rules es) (hl : LinearE es) : ∀ t2 : Nat, ∀ {t1 : Nat}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}, t1 < t2 →
    es[t1]? = some (.st (.user (Fact.St_C id a1 b1 p1 c1))) →
    es[t2]? = some (.st (.user (Fact.St_C id a2 b2 p2 c2))) →
    ∃ c ri, es[c]? = some (.ev ri) ∧ t1 ∈ ri.linear ∧ c < t2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 id a1 b1 p1 c1 a2 b2 p2 c2 h12 ht1 ht2
  rcases stC_prod2 hes ht2 with ⟨pre, σ, hs, hst, rfl, hid, -, -, -, -⟩ | ⟨e, u, ri, ph0, c0, he, hu, hue, rfl, hfu, -⟩
  · obtain ⟨pre', σ', hs', hst', hle, hid', -, -⟩ := rootC hes t1 ht1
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

theorem afterC (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 u1 u2 : Nat} {r1 r2 : RuleInstance Action}
    {id a1 b1 p1 c1 a2 b2 p2 c2 : Bytes}
    (he1 : es[e1]? = some (.ev r1)) (hu1 : u1 ∈ r1.linear) (hu1e : u1 < e1)
    (hf1 : es[u1]? = some (.st (.user (Fact.St_C id a1 b1 p1 c1))))
    (he2 : es[e2]? = some (.ev r2)) (hu2 : u2 ∈ r2.linear)
    (hf2 : es[u2]? = some (.st (.user (Fact.St_C id a2 b2 p2 c2)))) (h12 : e1 < e2) : e1 < u2 := by
  rcases Nat.lt_trichotomy u2 u1 with h | h | h
  · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapC hes hl u1 h hf2 hf1
    have := same_consumer hl hc he2 huc hu2
    omega
  · subst h
    have := same_consumer hl he1 he2 hu1 hu2
    omega
  · rcases Nat.lt_or_ge e1 u2 with h' | h'
    · exact h'
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapC hes hl u2 h hf1 hf2
      have := same_consumer hl hc he1 huc hu1
      omega

/-- The counter of a session never decreases along its chain. -/
theorem C_after (hes : ReachableE rules es) (hl : LinearE es) : ∀ s : Nat, ∀ {x ux : Nat}
    {rx : RuleInstance Action} {id a0 b0 p0 c0 a b ph c : Bytes}, es[x]? = some (.ev rx) → ux ∈ rx.linear → ux < x →
    es[ux]? = some (.st (.user (Fact.St_C id a0 b0 p0 c0))) → x < s →
    es[s]? = some (.st (.user (Fact.St_C id a b ph c))) →
    ∃ a1 b1 p1 n m, es[x + 1]? = some (.st (.user (Fact.St_C id a1 b1 p1 (Sn n)))) ∧ c = Sn m ∧ n ≤ m := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro x ux rx id a0 b0 p0 c0 a b ph c hx hux huxx hfx hxs hs
  rcases stC_prod2 hes hs with ⟨pre, σ, hs', hst, hsp, hid, -, -, -, -⟩ | ⟨e, u, ri, ph1, c1, he, hu, hue, hse, hfu, hk⟩
  · obtain ⟨pre', σ', hs'', hst', hle', hid', -, -⟩ := rootC hes ux hfx
    have h0 : freshValue (pre.length + 0) 32 = freshValue (pre'.length + 0) 32 := by
      simp only [Nat.add_zero]; exact hid.symm.trans hid'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) h0
    omega
  · obtain ⟨m, hm⟩ := stC_cnt hes s hs
    rcases Nat.lt_trichotomy u ux with h | h | h
    · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapC hes hl ux h hfu hfx
      have := same_consumer hl hc he huc hu
      omega
    · subst h
      have := same_consumer hl he hx hu hux
      refine ⟨a, b, ph, m, m, ?_, hm, Nat.le_refl _⟩
      rw [show x + 1 = s by omega, ← hm]; exact hs
    · rcases Nat.lt_or_ge x u with hxu | hxu
      · obtain ⟨a1, b1, p1, n, m', h1, hm', hnm⟩ := ih u (by omega) hx hux huxx hfx hxu hfu
        refine ⟨a1, b1, p1, n, m, h1, hm, ?_⟩
        rcases hk with ⟨-, hcc, -⟩ | ⟨-, hcc, -⟩ | ⟨-, -, hcc, -⟩
        · rw [hcc, hm'] at hm; have := Sn_inj hm; omega
        · rw [hcc, hm'] at hm; have := Sn_inj (show Sn (m' + 1) = Sn m from hm); omega
        · rw [hcc, hm'] at hm; have := Sn_inj hm; omega
      · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapC hes hl u h hfx hfu
        have := same_consumer hl hc hx huc hux
        omega

/-- States of one role with the same keys belong to one session (`pairings_unique`). -/
theorem same_idC (hes : ReachableE rules es)
    (hpu : ∀ id1 id2 role ki kr i j, ActionAt (build es) i (LAction.user (Action.Paired id1 role ki kr)) ∧
      ActionAt (build es) j (LAction.user (Action.Paired id2 role ki kr)) → i = j)
    {u0 u2 : Nat} {id0 id2 a b p0 c0 p2 c2 : Bytes}
    (h0 : es[u0]? = some (.st (.user (Fact.St_C id0 a b p0 c0))))
    (h2 : es[u2]? = some (.st (.user (Fact.St_C id2 a b p2 c2)))) : id0 = id2 := by
  obtain ⟨q0, σ0, hs0, hst0, -, hid0, ha0, hb0⟩ := rootC hes u0 h0
  obtain ⟨q2, σ2, hs2, hst2, -, hid2, ha2, hb2⟩ := rootC hes u2 h2
  have hk := pk_inj (hb0.symm.trans hb2)
  have hP0 := act_of_step hst0 (a := Action.Paired (freshVec q0.length BindState_C.nFresh)[0] (pub "C") σ0.ltkA σ0.ltkB)
    (by simp [BindState_C])
  have hP2 := act_of_step hst2 (a := Action.Paired (freshVec q2.length BindState_C.nFresh)[0] (pub "C") σ2.ltkA σ2.ltkB)
    (by simp [BindState_C])
  rw [← ha2, ha0, ← hk] at hP2
  have := hpu _ _ _ _ _ _ _ ⟨hP0, hP2⟩
  have hq : q0.length = q2.length := by simp only [BindState_C] at this; omega
  rw [hid0, hid2, hq]

/-- A detection: the server's state it consumes, its session and its check `InEq(scc, S(cw))`. -/
theorem detectW_step (hes : ReachableE rules es) {t : Nat} {k : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Detect k))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b nc nw cw scc : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_W id a b ⟪pub "m3", nc, nw⟫ cw))) ∧
      k = ⟪b, pk(a)⟫ ∧
      ActionAt (build es) t (LAction.user (Action.Session (pub "W") ⟪b, pk(a)⟫
        ⟪nc, nw⟫ scc)) ∧
      ActionAt (build es) t (LAction.user (Action.InEq scc S(cw))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Detect.injEq, reduceCtorEq, false_or] at hm
  subst hm
  obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
  simp only [Prem.fact] at hfu
  exact ⟨_, u, _, _, _, σ.nc, σ.nw, σ.cw, σ.scc, hst.event, hu, by simp only [W_detect]; omega, hfu, rfl,
    act_of_step hst (by simp [W_detect]), act_of_step hst (by simp [W_detect])⟩

/-- A server's session: the state it consumes, and the next state (with the counter check) or a
    detection. -/
theorem sessW_step (hes : ReachableE rules es) {t : Nat} {k d c : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.Session (pub "W") k d c))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b nc nw cw : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_W id a b ⟪pub "m3", nc, nw⟫ cw))) ∧
      k = ⟪b, pk(a)⟫ ∧ d = ⟪nc, nw⟫ ∧
      ((ActionAt (build es) t (LAction.user (Action.Eq c S(cw))) ∧
          es[t + 1]? = some (.st (.user (Fact.St_W id a b (pub "m1") c)))) ∨
        (ActionAt (build es) t (LAction.user (Action.Detect k)) ∧
          ∃ v1 v2 v3 v4 v5, es[t + 1]? = some (.st (.user (Fact.Remediate_W v1 v2 v3 v4 v5))))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2, pub_eq_pub] at hm; done)
  · simp only [W_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq,
      true_and, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, hst.event, hu, by simp only [W_detect]; omega, hfu, rfl, rfl,
      .inr ⟨act_of_step hst (by simp [W_detect]), _, _, _, _, _, hst.conc 0 (by simp [W_detect])⟩⟩
  · simp only [W_session, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq,
      true_and, false_or] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
    simp only [Prem.fact] at hfu
    exact ⟨_, u, _, _, _, _, _, _, hst.event, hu, by simp only [W_session]; omega, hfu, rfl, rfl,
      .inl ⟨act_of_step hst (by simp [W_session]), hst.conc 0 (by simp [W_session])⟩⟩

/-- A client's `Begin`: its step `C_1`, the state it consumes and the state it stores. -/
theorem beginC_step (hes : ReachableE rules es) {j : Nat} {k c : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Begin (pub "C") k c))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b nc0 cc nc nw inj : Bytes), es[j]? = some (.ev ri) ∧
      u ∈ ri.linear ∧ u < j ∧ es[u]? = some (.st (.user (Fact.St_C id a b ⟪pub "m2", nc0⟫ cc))) ∧
      k = ⟪pk(a), b⟫ ∧ c = S(cc) ∧
      es[j + 1]? = some (.st (.user (Fact.St_C id a b ⟪pub "m4", nc, nw, inj⟫ S(cc)))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2, pub_eq_pub] at hm; done)
  simp only [C_1, List.mem_cons, List.not_mem_nil, or_false, Action.Begin.injEq, reduceCtorEq,
    true_and, false_or] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u, hu, hlt, hfu⟩ := prem_first hst rfl rfl
  simp only [Prem.fact] at hfu
  exact ⟨_, u, _, _, _, _, _, _, _, _, hst.event, hu, by simp only [C_1]; omega, hfu, rfl, rfl,
    hst.conc 0 (by simp [C_1])⟩

/-- A client's `Complete` comes with its `Session('C', …)` (both logged by `C_2`). -/
theorem complete_session (hes : ReachableE rules es) {e : Nat} {k d c : Bytes}
    (h : ActionAt (build es) e (LAction.user (Action.Complete (pub "C") k d c))) :
    ActionAt (build es) e (LAction.user (Action.Session (pub "C") k d c)) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  simp only [C_2, List.mem_cons, List.not_mem_nil, or_false, Action.Complete.injEq, reduceCtorEq,
    true_and, false_or] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  exact act_of_step hst (by simp [C_2])

/-- A server's session at a step that logs `Completed`: the step `W_session`. -/
theorem completed_session (hes : ReachableE rules es) {t : Nat} {k d c id' : Bytes}
    (h1 : ActionAt (build es) t (LAction.user (Action.Session (pub "W") k d c)))
    (h2 : ActionAt (build es) t (LAction.user (Action.Completed id'))) :
    ∃ (ri : RuleInstance Action) (u : Nat) (id a b nc nw cw : Bytes), es[t]? = some (.ev ri) ∧ u ∈ ri.linear ∧
      u < t ∧ es[u]? = some (.st (.user (Fact.St_W id a b ⟪pub "m3", nc, nw⟫ cw))) ∧
      k = ⟪b, pk(a)⟫ ∧ d = ⟪nc, nw⟫ ∧
      ActionAt (build es) t (LAction.user (Action.Eq c S(cw))) ∧
      es[t + 1]? = some (.st (.user (Fact.St_W id a b (pub "m1") c))) := by
  obtain ⟨ri, u, id, a, b, nc, nw, cw, he, hu, hut, hfu, hk, hd, hb⟩ := sessW_step hes h1
  rcases hb with ⟨hEq, hst⟩ | ⟨hD, -⟩
  · exact ⟨ri, u, id, a, b, nc, nw, cw, he, hu, hut, hfu, hk, hd, hEq, hst⟩
  · exfalso
    obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h2
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
    obtain ⟨ri', hri', hmem⟩ := (actionAt_build trace_disjoint es _ _).1 hD
    rw [hst.event] at hri'
    obtain rfl := Entry.ev.inj (Option.some.inj hri')
    simp [Rule.instAt, mkInstance, W_session] at hmem

/-- **The client completed every round up to its counter**: a client state with counter `S^k('0')`
    (in phase `'m0'` or `<'m2', nc>` when `k' = k`) comes after a step `C_2` with `Complete` for the
    counter `S^k'('0')`, for each `1 ≤ k' ≤ k`. -/
theorem C_completed (hes : ReachableE rules es) : ∀ s : Nat, ∀ {id a b ph : Bytes} {k : Nat},
    es[s]? = some (.st (.user (Fact.St_C id a b ph (Sn k)))) → ∀ k', 1 ≤ k' →
    (k' < k ∨ (k' = k ∧ (ph = pub "m0" ∨ ∃ nc, ph = ⟪pub "m2", nc⟫))) →
    ∃ e nc nw, e < s ∧ ActionAt (build es) e (LAction.user (Action.Complete (pub "C")
      ⟪pk(a), b⟫ ⟪nc, nw⟫ (Sn k'))) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro id a b ph k hs k' hk1 hk'
  rcases stC_prod2 hes hs with ⟨-, -, -, -, -, -, -, -, -, hc⟩ | ⟨e, u, ri, ph0, c0, he, hu, hue, hse, hfu, hbr⟩
  · have : k = 0 := Sn_inj (show Sn k = Sn 0 from hc)
    rcases hk' with h | ⟨h, -⟩ <;> omega
  · obtain ⟨k0, hk0⟩ := stC_cnt hes u hfu
    rw [hk0] at hfu
    rcases hbr with ⟨hph0, hc, -⟩ | ⟨⟨nc0, hph0⟩, hc, nc', nw', inj', hph⟩ | ⟨-, hph, hc, nc', nw', hcomp⟩
    · have hkk : k = k0 := Sn_inj (hc.trans hk0)
      have hk'' : k' < k0 ∨ (k' = k0 ∧ (ph0 = pub "m0" ∨ ∃ nc, ph0 = ⟪pub "m2", nc⟫)) := by
        rcases hk' with h | ⟨h, -⟩
        · exact .inl (by omega)
        · exact .inr ⟨by omega, .inl hph0⟩
      obtain ⟨e', nc, nw, he's, h'⟩ := ih u (by omega) hfu k' hk1 hk''
      exact ⟨e', nc, nw, by omega, h'⟩
    · have hkk : k = k0 + 1 := Sn_inj (show Sn k = Sn (k0 + 1) by rw [hc, hk0]; rfl)
      have hk'' : k' < k0 ∨ (k' = k0 ∧ (ph0 = pub "m0" ∨ ∃ nc, ph0 = ⟪pub "m2", nc⟫)) := by
        rcases hk' with h | ⟨h, hph'⟩
        · rcases Nat.lt_or_ge k' k0 with h' | h'
          · exact .inl h'
          · exact .inr ⟨by omega, .inr ⟨nc0, hph0⟩⟩
        · exfalso
          rw [hph] at hph'
          rcases hph' with h'' | ⟨nc'', h''⟩
          · exact pub_ne_quad h''.symm
          · exact absurd (tuple_head h'') (pub_ne (by decide))
      obtain ⟨e', nc, nw, he's, h'⟩ := ih u (by omega) hfu k' hk1 hk''
      exact ⟨e', nc, nw, by omega, h'⟩
    · have hkk : k = k0 := Sn_inj (hc.trans hk0)
      rcases Nat.lt_or_ge k' k with h | h
      · obtain ⟨e', nc, nw, he's, h'⟩ := ih u (by omega) hfu k' hk1 (.inl (by omega))
        exact ⟨e', nc, nw, by omega, h'⟩
      · have hkk' : k' = k0 := by rcases hk' with h' | ⟨h', -⟩ <;> omega
        refine ⟨e, nc', nw', by omega, ?_⟩
        rw [hkk', ← hk0]; exact hcomp

end

/-- **`detect_sound`**, proven with both methods (see the header): with neither key compromised
    before the detection, the client's counter in the step `C_1` that the server's check names
    equals the server's counter, so the check `InEq(scc, S(cw))` fails. -/
theorem detect_sound_proof : detect_sound := by
  intro tr h hlin hres kc kw t1 hd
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
  rcases Classical.em (∃ t0, t0 < t1 ∧ ActionAt trP.erase t0 (LAction.user (Action.Compromise kc))) with hA | hA
  · exact .inl hA
  rcases Classical.em (∃ t0, t0 < t1 ∧ ActionAt trP.erase t0 (LAction.user (Action.Compromise kw))) with hB | hB
  · exact .inr hB
  exfalso
  -- the detection at `t1`
  obtain ⟨ri1, u, idW, aW, bW, nc, nw, cw, scc, he1, hu1, hut, hfu, hk, hsess, hineq⟩ := detectW_step hes (cv hd)
  obtain ⟨hkc, hkw⟩ := pair_inj' hk
  subst kc kw
  -- labels: the client's step `C_1` that the server's check names
  obtain ⟨r1', hr1', -, -, hWc⟩ := act_inv hinv (cv' hsess)
  rcases hWc rfl (fun x y hm => hres.1 x y t1 ⟨r1', hr1', hm⟩) nc nw rfl with ⟨j, idN, hNj, hBj⟩ |
      ⟨pkA, pkB, jc, hpk, hjc⟩
  rotate_left
  · rw [Trace.erase_prefix] at hjc
    obtain ⟨hjct, hjc⟩ := actionAt_prefix hjc
    obtain ⟨hA', -⟩ := pair_inj' hpk
    rw [← hA'] at hjc
    exact hA ⟨jc, hjct, hjc⟩
  rw [Trace.erase_prefix] at hNj hBj
  obtain ⟨hjt, hNj⟩ := actionAt_prefix hNj
  obtain ⟨-, hBj⟩ := actionAt_prefix hBj
  obtain ⟨rj, uC, idC, aC, bC, nc0, cc, ncC, nwC, injC, hej, huC, huCj, hfuC, hkC, hscc, -⟩ := beginC_step hes (cv hBj)
  obtain ⟨hb1, hb2⟩ := pair_inj' hkC
  subst bW bC scc
  obtain ⟨na, rfl⟩ := stW_cnt hes heqt u hfu
  obtain ⟨nb, rfl⟩ := stC_cnt hes uC hfuC
  -- each completed client round goes back to a server round with the same counter
  have hi : nb ≤ na := by
    cases nb with
    | zero => exact Nat.zero_le _
    | succ b' =>
      rcases stC_prod2 hes hfuC with ⟨-, -, -, -, -, -, -, -, hph, -⟩ |
          ⟨e0, uC', r0, ph0, c0, he0, huC', huC'e, hse0, hfuC', hk0⟩
      · exact (pub_ne_pair hph.symm).elim
      rcases hk0 with ⟨hph0, hc0, -⟩ | ⟨-, -, nc', nw', inj', hph⟩ | ⟨-, hph, -⟩
      rotate_left
      · exact absurd (tuple_head hph) (pub_ne (by decide))
      · exact (pub_ne_pair hph.symm).elim
      subst ph0 c0
      rcases stC_prod2 hes hfuC' with ⟨-, -, -, -, -, -, -, -, -, hc1⟩ |
          ⟨e, u2, r2, ph2, c2, he2, hu2, hu2e, hse2, hfu2, hk2⟩
      · exact (pub_ne_S hc1.symm).elim
      rcases hk2 with ⟨-, -, nc', hph⟩ | ⟨-, -, nc', nw', inj', hph⟩ | ⟨-, -, hc2, nc2, nw2, hcomp⟩
      · exact (pub_ne_pair hph).elim
      · exact (pub_ne_quad hph).elim
      obtain ⟨r2', hr2', -, hCc⟩ := act_inv hinv (cv' hcomp)
      rcases hCc rfl (fun x y hm => hres.1 x y e ⟨r2', hr2', hm⟩) with ⟨j2, hj2, -⟩ | ⟨pkA, pkB, jc, hpk, hjc⟩
      rotate_left
      · rw [Trace.erase_prefix] at hjc
        obtain ⟨hjce, hjc⟩ := actionAt_prefix hjc
        obtain ⟨-, hB'⟩ := pair_inj' hpk
        rw [← hB'] at hjc
        exact (hB ⟨jc, by omega, hjc⟩).elim
      rw [Trace.erase_prefix] at hj2
      obtain ⟨hj2e, hj2⟩ := actionAt_prefix hj2
      obtain ⟨ri3, u3, id3, a3, b3, nc3, nw3, cw3, he3, hu3, hu3j, hfu3, hk3, -, hb3⟩ := sessW_step hes (cv hj2)
      obtain ⟨hb3', ha3⟩ := pair_inj' hk3
      have ha3' := pk_inj ha3
      subst a3 b3
      have hid3 := same_idW hes hpu hfu hfu3
      subst id3
      have h3u := afterW hes hl he3 hu3 hu3j hfu3 he1 hu1 hfu (by omega)
      obtain ⟨a1, b1, p1, n, m, h1, hm, hnm⟩ := W_after hes hl heqt u he3 hu3 hu3j hfu3 h3u hfu
      have hmn := Sn_inj hm
      rcases hb3 with ⟨-, hst3⟩ | ⟨-, v1, v2, v3, v4, v5, hrem⟩
      · rw [hst3] at h1
        have hS3 := (Fact.St_W.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1)))).2.2.2.2
        rw [← hc2] at hS3
        have := Sn_inj hS3
        omega
      · rw [hrem] at h1; simp at h1
  -- the server's last completed round goes back to an earlier client step `C_1`
  have hii : na ≤ nb := by
    cases na with
    | zero => exact Nat.zero_le _
    | succ a' =>
      rcases stW_prod2 hes hfu with ⟨-, -, -, -, -, -, -, -, hph, -⟩ |
          ⟨g, u', rg, ph', c', heg, hu', hu'g, hug, hfu', hk'⟩
      · exact (pub_ne_triple hph.symm).elim
      rcases hk' with ⟨hph0, hcc, p, nc', hgp, hph⟩ | ⟨-, -, -, hph, -, -⟩
      rotate_left
      · exact (pub_ne_triple hph.symm).elim
      have hnw : nw = freshValue p 32 := by
        have l := tuple_inj sig_known rfl (by simp) hph
        have f2 := congrArg (fun l => l[2]?) l
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at f2
        exact f2
      subst c' nw ph'
      rcases stW_prod2 hes hfu' with ⟨-, -, -, -, -, -, -, -, -, hc0⟩ |
          ⟨e, u4, r4, ph4, c4, he4, hu4, hu4e, hse4, hfu4, hk4⟩
      · exact (pub_ne_S hc0.symm).elim
      rcases hk4 with ⟨-, -, p', nc5, -, hph4⟩ | ⟨nc4, nw4, -, -, hs4, -⟩
      · exact (pub_ne_triple hph4).elim
      obtain ⟨r4', hr4', -, -, hWc4⟩ := act_inv hinv (cv' hs4)
      rcases hWc4 rfl (fun x y hm => hres.1 x y e ⟨r4', hr4', hm⟩) nc4 nw4 rfl with ⟨j', idN', -, hBj'⟩ |
          ⟨pkA, pkB, jc, hpk, hjc⟩
      rotate_left
      · rw [Trace.erase_prefix] at hjc
        obtain ⟨hjce, hjc⟩ := actionAt_prefix hjc
        obtain ⟨hA', -⟩ := pair_inj' hpk
        rw [← hA'] at hjc
        exact (hA ⟨jc, by omega, hjc⟩).elim
      rw [Trace.erase_prefix] at hBj'
      obtain ⟨hj'e, hBj'⟩ := actionAt_prefix hBj'
      obtain ⟨rj', uC2, idC2, aC2, bC2, nc02, cc2, ncC2, nwC2, injC2, hej', huC2, huC2j, hfuC2, hkC2, hscc2, hnext2⟩ :=
        beginC_step hes (cv hBj')
      obtain ⟨hb1', hb2'⟩ := pair_inj' hkC2
      have haC := pk_inj hb1'
      subst aC2 bC2
      have hcc2 : cc2 = Sn a' := S_inj (a := cc2) (b := Sn a') hscc2.symm
      have hidC := same_idC hes hpu hfuC hfuC2
      subst idC2
      -- the server's nonce of the current round is received by the client at `j`, after it was generated
      obtain ⟨rN, hrN, -, -, hnwP⟩ := act_inv hinv hNj
      have hpj : p < j := by
        have hw := freshAt_wellFormed (t := p) (Bytes.wellFormed_of_invariant _ _ hnwP.1)
        rw [Trace.length_prefix] at hw
        omega
      have hj'u := afterC hes hl hej' huC2 huC2j hfuC2 hej huC hfuC (by omega)
      obtain ⟨a1, b1, p1, n, m, h1, hm, hnm⟩ := C_after hes hl uC hej' huC2 huC2j hfuC2 hj'u hfuC
      have hmn := Sn_inj hm
      rw [hnext2] at h1
      have hS1 := (Fact.St_C.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1)))).2.2.2.2
      rw [hcc2] at hS1
      have := Sn_inj (show Sn (a' + 1) = Sn n from hS1)
      omega
  have hab : na = nb := Nat.le_antisymm hii hi
  subst hab
  exact hres.2.1 _ _ t1 (cv' hineq) rfl

/-- **`unmatching_implies_detect_with_W_uncompromised`**, proven with both methods: the server's
    sessions at `t1 < t3` are both `W_session` steps of one chain (no detection at `t3`; a detection
    at `t1` would end the chain), so the counter `c1 = S^(x+1)('0')` of `t1` is below the counter of
    `t3`, which the client's `Begin` at `t2` carries. The client's counter thus passed `c1`, so its
    step `C_2` completed that round (`C_completed`) and logged `Session('C', …, c1)`; its check of the
    server's `m4` names a `W_session` step with the same counter (unless the server's key is
    compromised), which is the step `t1` (counters strictly increase along the chain), so the nonces
    are those of `t1`. -/
theorem unmatching_implies_detect_with_W_uncompromised_proof : unmatching_implies_detect_with_W_uncompromised := by
  intro tr h hlin hres keys nonces1 nonces2 c1 c2 t1 t2 t3 ⟨h13, hBc, hS3, hnd, hS1⟩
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
  rcases Classical.em (∃ kc kw tc, keys = ⟪kc, kw⟫ ∧
      ActionAt trP.erase tc (LAction.user (Action.Compromise kw))) with hK | hK
  · exact .inr hK
  left
  -- the server's session at `t3`: no detection
  obtain ⟨ri3, u3, idW, aW, bW, nc3, nw3, cw3, he3, hu3, hu3t, hfu3, hk3, -, hb3⟩ := sessW_step hes (cv hS3)
  obtain ⟨hEq3, -⟩ := hb3.resolve_right (fun ⟨hD, _⟩ => hnd (cv' hD))
  subst keys
  -- the server's session at `t1`, in the same chain
  obtain ⟨ri1, u1, id1, a1, b1, nc1, nw1, cw1, he1, hu1, hu1t, hfu1, hk1, hd1, hb1⟩ := sessW_step hes (cv hS1)
  obtain ⟨hb, ha⟩ := pair_inj' hk1
  have ha' := pk_inj ha
  subst a1 b1 nonces1
  have hid1 := same_idW hes hpu hfu3 hfu1
  subst id1
  have h1u3 := afterW hes hl he1 hu1 hu1t hfu1 he3 hu3 hfu3 h13
  obtain ⟨a', b', p', n, m, h1, hm, hnm⟩ := W_after hes hl heqt u3 he1 hu1 hu1t hfu1 h1u3 hfu3
  rcases hb1 with ⟨hEq1, hst1⟩ | ⟨-, v1, v2, v3, v4, v5, hrem⟩
  rotate_left
  · rw [hrem] at h1; simp at h1
  obtain ⟨x1, rfl⟩ := stW_cnt hes heqt u1 hfu1
  have hc1 : c1 = Sn (x1 + 1) := heqt _ _ _ hEq1
  subst hm hc1
  rw [hst1] at h1
  have hS1' := (Fact.St_W.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1)))).2.2.2.2
  have hn := Sn_inj hS1'
  -- the client's `Begin` at `t2`: its counter is the server's counter at `t3`
  obtain ⟨rj, uC, idC, aC, bC, nc0, cc, ncC, nwC, injC, hej, huC, huCj, hfuC, hkC, hcc, -⟩ := beginC_step hes (cv hBc)
  obtain ⟨hb1', hb2'⟩ := pair_inj' hkC
  subst bW bC
  have hcc' : cc = Sn m := S_inj (a := cc) (b := Sn m) (hcc.symm.trans (heqt _ _ _ hEq3))
  rw [hcc'] at hfuC
  -- the client completed the round with counter `c1`
  obtain ⟨e, ncE, nwE, heu, hcomp⟩ := C_completed hes uC hfuC (x1 + 1) (by omega)
    (by rcases Nat.lt_or_ge (x1 + 1) m with h | h
        · exact .inl h
        · exact .inr ⟨by omega, .inr ⟨nc0, rfl⟩⟩)
  obtain ⟨r2', hr2', -, hCc⟩ := act_inv hinv (cv' hcomp)
  rcases hCc rfl (fun x y hm => hres.1 x y e ⟨r2', hr2', hm⟩) with ⟨j2, hj2, id', hcm⟩ | ⟨pkA, pkB, jc, hpk, hjc⟩
  rotate_left
  · rw [Trace.erase_prefix] at hjc
    obtain ⟨-, hjc⟩ := actionAt_prefix hjc
    obtain ⟨-, hB'⟩ := pair_inj' hpk
    rw [← hB'] at hjc
    exact (hK ⟨_, _, jc, rfl, hjc⟩).elim
  rw [Trace.erase_prefix] at hj2 hcm
  obtain ⟨hj2e, hj2⟩ := actionAt_prefix hj2
  obtain ⟨-, hcm⟩ := actionAt_prefix hcm
  obtain ⟨ri2, u2, id2, a2, b2, nc2, nw2, cw2, he2, hu2, hu2j, hfu2, hk2, hd2, hEq2, hst2⟩ :=
    completed_session hes (cv hj2) (cv hcm)
  obtain ⟨hb2, ha2⟩ := pair_inj' hk2
  have ha2' := pk_inj ha2
  subst a2 b2
  have hid2 := same_idW hes hpu hfu3 hfu2
  subst id2
  obtain ⟨y, rfl⟩ := stW_cnt hes heqt u2 hfu2
  have hy : x1 = y := Sn_inj (S_inj (b := Sn y) (heqt _ _ _ hEq2))
  subst hy
  rcases Nat.lt_trichotomy j2 t1 with hlt | rfl | hgt
  · exfalso
    have h2u := afterW hes hl he2 hu2 hu2j hfu2 he1 hu1 hfu1 hlt
    obtain ⟨a'', b'', p'', n', m', h1', hm', hnm'⟩ := W_after hes hl heqt u1 he2 hu2 hu2j hfu2 h2u hfu1
    rw [hst2] at h1'
    have := Sn_inj (Fact.St_W.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1')))).2.2.2.2
    have := Sn_inj hm'
    omega
  · -- the same step: it consumed one state
    have hu12 : u1 = u2 := by
      rcases Nat.lt_trichotomy u1 u2 with h | h | h
      · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapW hes hl u2 h hfu1 hfu2
        have := same_consumer hl hc he1 huc hu1
        omega
      · exact h
      · obtain ⟨c', rc, hc, huc, hcu⟩ := no_overlapW hes hl u1 h hfu2 hfu1
        have := same_consumer hl hc he2 huc hu2
        omega
    subst hu12
    rw [hfu1] at hfu2
    have hph := (Fact.St_W.inj (LFact.user.inj (Entry.st.inj (Option.some.inj hfu2)))).2.2.2.1
    have l := tuple_inj sig_known rfl (by simp) hph
    have f1 := congrArg (fun l => l[1]?) l
    have f2 := congrArg (fun l => l[2]?) l
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at f1 f2
    rw [hd2, ← f1, ← f2] at hcomp
    exact ⟨e, cv' (complete_session hes hcomp)⟩
  · exfalso
    have h1u := afterW hes hl he1 hu1 hu1t hfu1 he2 hu2 hfu2 hgt
    obtain ⟨a'', b'', p'', n', m', h1', hm', hnm'⟩ := W_after hes hl heqt u2 he1 hu1 hu1t hfu1 h1u hfu2
    rw [hst1] at h1'
    have := Sn_inj (Fact.St_W.inj (LFact.user.inj (Entry.st.inj (Option.some.inj h1')))).2.2.2.2
    have := Sn_inj hm'
    omega

end Keyless_SSL_Modified
