/-
  Design document §14 item 31 (D99): `secret` of `examples/sapic/fast/basic/channels1.spthy`, on
  Tamarin's translation of the process `new c; ((new a; event Secret(a); out(c, a); out(c)) ||
  (in(c, x); event Received(x)))`, with Bob DyLean's methodology and the origin lemmas.

  The channel `c` is sent after `a` was sent on it; so the translation has, besides the private
  communication (`Message`/`Ack`), the public variant `outca_0_11111` of `out(c, a)`, which sends
  `a` if the attacker knows `c` (premise `In(c)`).
  **Labels.** `c` is corrupt once a state `State_111111(a', c)` (after `out(c, a)`, before
  `out(c)`) is stored (`Label.ofStored`); `a` is corrupt once a step of `outca_0_11111` consumed a
  state `State_11111(a, c')` (`aLab`, read from the events and the entries; the step reads its
  premises at its handles, `RuleInvP`). So both outputs are publishable.
  **The lemma.** `K(a)` makes `a`'s label corrupt: a step `E` of `outca_0_11111` consumed
  `State_11111(a, c)` and read `In(c)`, before which `c` was publishable, so a `State_111111(a'', c)`
  was stored before `E`. It was stored by a step that consumed `State_11111(a'', c)` (directly, or
  through `outca_1_11111` and its `Semistate_111111`), which is unique by `c`: the step that `E` is
  (linearity), which runs after it, or a step of another rule, which consumes the same fact.
-/
import Distribution.examples.sapic.fast.basic.channels1.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace ChannelsTestOne

#tamarin_proof_traces

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Labels and invariants -/

/-- `c` is corrupt once the state before `out(c)` is stored. -/
def cLab (c : Bytes) : Label :=
  Label.ofStored (fun f => ∃ a, f = Fact.State_111111 a c) (fun _ => Label.pub)

/-- `a` is corrupt once a step of the public variant of `out(c, a)` consumed `State_11111(a, c)`. -/
def aLab (a : Bytes) : Label where
  IsCorrupt tr := ∃ (i : Nat) (ri : RuleInstance Action) (h : Nat) (c : Bytes), tr.EventLoggedAt ri i ∧ ri.rule = "outca_0_11111" ∧
    ri.linear[0]? = some h ∧ (tr.at? h : Option (StE Fact)) = some ⟨LFact.user (Fact.State_11111 a c)⟩
  isCorrupt_mono tr1 tr2 hle := fun ⟨i, ri, h, c, hi, hr, hl, hh⟩ =>
    ⟨i, ri, h, c, Trace.EventLoggedAt.mono ri i tr1 tr2 hle hi, hr, hl, by
      have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 h hle
      rw [hh] at this
      exact this⟩

def cOk (c : Bytes) (tr : ProofTrace) : Prop := c.Invariant tr ∧ c.label tr = cLab c
def aOk (a : Bytes) (tr : ProofTrace) : Prop := a.Invariant tr ∧ a.label tr = aLab a

theorem label_lift {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hi : x.Invariant tr1)
    (hl : x.label tr1 = L) : x.Invariant tr2 ∧ x.label tr2 = L :=
  ⟨Bytes.Invariant.mono_fast x tr1 tr2 hle hi,
    by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant x tr1 hi)]; exact hl⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_1 c | .State_11 c | .State_111 c => cOk c tr
    | .State_1111 a c | .State_11111 a c | .State_111111 a c | .Semistate_111111 a c
    | .State_1111111 a c => aOk a tr ∧ cOk c tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_1 c | State_11 c | State_111 c => exact label_lift hle h.1 h.2
    | State_1111 a c | State_11111 a c | State_111111 a c | Semistate_111111 a c | State_1111111 a c =>
      exact ⟨label_lift hle h.1.1 h.1.2, label_lift hle h.2.1 h.2.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret a => aOk a tr
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

/-- A rule without outputs whose actions have trivial invariants, and whose conclusions' invariants
    follow from its premises'. -/
theorem pass_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hact : ∀ σ fr, ∀ a ∈ r.actions σ fr, ∀ as tr, ActInv.inv a as tr)
    (hconc : ∀ σ fr (tr tr' : ProofTrace), tr ≤ tr' →
      (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
      ∀ c ∈ r.concs σ fr, FactInv.inv c tr') :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨?_, fun tr' hle _ _ => ⟨hconc σ fr tr tr' hle hprems, by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  exact hact σ fr a ha _ _⟩

set_option hygiene false in
/-- A rule whose conclusions have the invariant of its first premise (or a trivial one). -/
macro "pass " R:ident : tactic => `(tactic| (
  refine pass_ok _ (fun _ _ => rfl) (by simp [ActInv.inv, $R:ident]) ?_
  intro σ fr tr tr' hle hp c hc
  simp only [$R:ident, List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals first
    | (have h0 := prem_k hp 0 rfl
       simp only [Prem.fact, stateInv_user] at h0
       repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals first | trivial | exact FactInv.inv_later _ tr tr' hle h0)
    | (repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals trivial)))

theorem newc_ok : RuleInv newc_0_ (fun _ _ => (fun c => cLab c, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newc_0_, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newc_0_]⟩⟩
  intro c hc
  simp only [newc_0_, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := hfr 0 (by decide)
  exact label_lift hle hi hl⟩

theorem newa_ok : RuleInv newa_0_111 (fun _ _ => (fun a => aLab a, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newa_0_111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newa_0_111]⟩⟩
  intro c hc
  simp only [newa_0_111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := hfr 0 (by decide)
  exact ⟨label_lift hle hi hl, label_lift hle h.1 h.2⟩⟩

theorem secret_ok : RuleInv eventSecreta_0_1111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventSecreta_0_1111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventSecreta_0_1111, List.mem_singleton] at ha
    subst ha
    exact h.1
  · intro c hc
    simp only [eventSecreta_0_1111, List.mem_singleton] at hc
    subst hc
    exact ⟨label_lift hle h.1.1 h.1.2, label_lift hle h.2.1 h.2.2⟩⟩

/-- A corrupt label flows to `pub`. -/
theorem canFlow_of_corrupt {L : Label} {tr : ExecTrace} (h : L.IsCorrupt tr) : L.CanFlow Label.pub tr :=
  fun _ hle _ => L.isCorrupt_mono _ _ hle h

/-- **The public variant of `out(c, a)`**: its event makes `a` corrupt. -/
theorem outca_ok : RuleInvP outca_0_11111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl2 : hs.length = 2 := by rw [hlen]; simp [outca_0_11111]
  match hs, hl2 with
  | [u0, u1], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outca_0_11111, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outca_0_11111, List.mem_singleton] at hc
    subst hc
    exact ⟨label_lift hle h.1.1 h.1.2, label_lift hle h.2.1 h.2.2⟩
  · intro m hm
    simp only [outca_0_11111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hi, hl⟩ := label_lift hle h.1.1 h.1.2
    refine ⟨hi, ?_⟩
    rw [hl]
    refine canFlow_of_corrupt ⟨_, _, u0, σ.«c.1», hlog, rfl, by simp [mkInstance, outca_0_11111, Prem.isLinear], ?_⟩
    have := Trace.at?.mono (EntryT := StE Fact) _ _ u0 (Trace.erase.mono _ _ hle)
    rw [hu] at this
    exact this⟩

/-- **`out(c)`**: its step read the state that makes `c` corrupt. -/
theorem outc_ok : RuleInvP outc_0_111111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outc_0_111111]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outc_0_111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outc_0_111111, List.mem_singleton] at hc
    subst hc
    exact ⟨label_lift hle h.1.1 h.1.2, label_lift hle h.2.1 h.2.2⟩
  · intro m hm
    simp only [outc_0_111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hi, hl⟩ := label_lift hle h.2.1 h.2.2
    refine ⟨hi, ?_⟩
    rw [hl]
    exact canFlow_of_corrupt ⟨_, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩, ⟨_, rfl⟩,
      Label.isCorrupt_pub _⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact ⟨_, RuleInv.toP (by pass Init)⟩
  · exact ⟨_, newc_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1)⟩
  · exact ⟨_, RuleInv.toP (by pass P_0_11)⟩
  · exact ⟨_, newa_ok.toP⟩
  · exact ⟨_, secret_ok.toP⟩
  · exact ⟨_, outca_ok⟩
  · exact ⟨_, RuleInv.toP (by pass outca_1_11111)⟩
  · exact ⟨_, RuleInv.toP (by pass outca_2_11111)⟩
  · exact ⟨_, outc_ok⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1111111)⟩
  · exact ⟨_, RuleInv.toP (by pass Q_0_12)⟩
  · exact ⟨_, RuleInv.toP (by pass incx_0_121)⟩
  · exact ⟨_, RuleInv.toP (by pass incx_1_121)⟩
  · exact ⟨_, RuleInv.toP (by pass incx_2_121)⟩
  · exact ⟨_, RuleInv.toP (by pass incx_3_121)⟩
  · exact ⟨_, RuleInv.toP (by pass eventReceivedx_0_1211)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_12111)⟩

/-! ## The lemma -/

-- helpers on actions, known values and labels (design document §16)
#tamarin_proof_kit

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init newc_0_ p_0_1 P_0_11 newa_0_111 eventSecreta_0_1111 outca_0_11111 outca_1_11111 outca_2_11111 outc_0_111111 p_0_1111111 Q_0_12 incx_0_121 incx_1_121 incx_2_121 incx_3_121 eventReceivedx_0_1211 p_0_12111

/-- **The public variant of `out(c, a)` never runs**: before it reads `In(c)`, `c` is publishable,
    so a state `State_111111(a'', c)` is stored before it, by a step that consumed the
    `State_11111(_, c)` it consumes. -/
theorem no_public_out {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes_eq : trP.erase = build es) (hes : ReachableE rules es) (hl : LinearE es)
    {pE : List (Entry Fact Action)} {σE : outca_0_11111.Vars} {hsE : List Nat}
    (hE : StepAt rules es pE outca_0_11111 σE hsE) : False := by
  obtain ⟨u0, -, hu0, hl0⟩ := step_prem hE 0 rfl
  obtain ⟨u1, hu1lt, hu1, -⟩ := step_prem hE 1 rfl
  have hc1 : σE.«c.1».Publishable (trP.prefix u1) :=
    stored_inv hinv (by rw [hes_eq]; exact build_at_st trace_disjoint hu1)
  have hs0 : aOk σE.«a.1» (trP.prefix u0) ∧ cOk σE.«c.1» (trP.prefix u0) :=
    stored_inv hinv (by rw [hes_eq]; exact build_at_st trace_disjoint hu0)
  have hcl : σE.«c.1».label (trP.prefix u1) = cLab σE.«c.1» := by
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hc1.1),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hs0.2.1), hs0.2.2]
  have hcor := corrupt_of_canFlow hc1.2
  rw [hcl, Trace.erase_prefix] at hcor
  obtain ⟨f, hf, ⟨a'', rfl⟩, -⟩ := hcor
  obtain ⟨s, hs, hsat⟩ := stored_prefix hf
  rw [hes_eq] at hsat
  have hes_s := es_of_build_at trace_disjoint hsat
  rcases origin_State_111111 hes hes_s with ⟨p', σ', hs', hE', rfl, -, hc'⟩ | ⟨p2, σ2, hs2, h2, rfl, -, hc2⟩
  · obtain ⟨v0, -, hv0, hlv0⟩ := step_prem hE' 0 rfl
    simp only [Prem.fact] at hv0
    rw [hc'] at hv0
    have := same_State_11111_1 hes hl hv0 hu0
    subst this
    have := (same_step_consume rule_names_nodup hl hE' hE (hlv0 rfl) (hl0 rfl)).1
    have e : outca_0_11111.nFresh = 0 := rfl
    omega
  · obtain ⟨w, -, hw, -⟩ := step_prem h2 0 rfl
    obtain ⟨pO, σO, hsO, hO, rfl, -, hcO⟩ := origin_Semistate_111111 hes hw
    obtain ⟨v0, -, hv0, hlv0⟩ := step_prem hO 0 rfl
    simp only [Prem.fact] at hv0
    rw [hcO, hc2] at hv0
    have := same_State_11111_1 hes hl hv0 hu0
    subst this
    have := congrArg Rule.name (same_step_consume rule_names_nodup hl hO hE (hlv0 rfl) (hl0 rfl)).2
    simp at this

theorem secret_proof : secret := by
  intro tr h hlin _ x i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hx : aOk x (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hxi, hxc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hxi),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hx.1), hx.2] at hxc
  obtain ⟨e, re, -, -, he, hname, -, -⟩ := hxc
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  rw [hes_eq] at hlin he
  have hl := (linear_build trace_disjoint es).1 hlin
  rw [eventLoggedAt_build trace_disjoint] at he
  obtain ⟨pE, σE, hsE, hE, -, -⟩ :=
    rule_event hes rule_names_nodup he (r := outca_0_11111) (by simp) hname (by decide)
  exact no_public_out hinv hes_eq hes hl hE

end ChannelsTestOne
