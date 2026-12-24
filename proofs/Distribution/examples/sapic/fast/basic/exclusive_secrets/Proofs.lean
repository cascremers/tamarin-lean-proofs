/-
  Design document §14 item 31 (D99): `exclusive_secrets` and `sanity` of
  `examples/sapic/fast/basic/exclusive-secrets.spthy`, on Tamarin's translation of the process
  `in(x); insert store, x; event SetStore(x); new a; new b; event Secret(a, b); !P` with
  `P = lookup store as v in if v = left() then out(a) else if v = right() then out(b) else 0`, with
  Bob DyLean's methodology and the origin lemmas.

  **Labels.** `a` is corrupt once a state `State_1111111111(a, …)` (the then branch of
  `if v = left()`, before `out(a)`) is stored, `b` once a state `State_11111111121(…, b, …)` (the
  branch before `out(b)`) is stored (`Label.ofStored`); so the two outputs are publishable, as their
  steps read these states (`RuleInvP`), and everything else sent is nothing.
  **The lemmas.** `K(a)` makes `a`'s label corrupt: some `State_1111111111(a, b', v, x')` was stored,
  by the then branch `ifvleft_0_111111111` (`Pred_Eq(v, left())`, so `v = left()`), after the
  lookup (`IsIn(store, v)`). By `set_in`, `Insert(store, v)` was logged, by the only insert
  `insertstorex_0_1`, which runs once (it consumes the `State_1(x)` of the input after `Init`, which
  runs once). Likewise `K(b)` gives `Insert(store, right())`: the same step, but
  `left() ≠ right()`. And the insert's `x` is the one of `SetStore(x)`.
-/
import Distribution.examples.sapic.fast.basic.exclusive_secrets.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace ExclusiveSecrets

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

/-- `a` is corrupt once the state before `out(a)` is stored. -/
def aLab (a : Bytes) : Label :=
  Label.ofStored (fun f => ∃ b v x, f = Fact.State_1111111111 a b v x) (fun _ => Label.pub)

/-- `b` is corrupt once the state before `out(b)` is stored. -/
def bLab (b : Bytes) : Label :=
  Label.ofStored (fun f => ∃ a v x, f = Fact.State_11111111121 a b v x) (fun _ => Label.pub)

def abOk (a b : Bytes) (tr : ProofTrace) : Prop :=
  a.Invariant tr ∧ a.label tr = aLab a ∧ b.Invariant tr ∧ b.label tr = bLab b

theorem label_lift {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hi : x.Invariant tr1)
    (hl : x.label tr1 = L) : x.Invariant tr2 ∧ x.label tr2 = L :=
  ⟨Bytes.Invariant.mono_fast x tr1 tr2 hle hi,
    by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant x tr1 hi)]; exact hl⟩

theorem abOk_later {a b : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : abOk a b tr1) : abOk a b tr2 :=
  let ⟨h1, h2⟩ := label_lift hle h.1 h.2.1
  let ⟨h3, h4⟩ := label_lift hle h.2.2.1 h.2.2.2
  ⟨h1, h2, h3, h4⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_ | .State_1 _ | .State_11 _ | .State_111 _ => True
    | .State_1111 a _ => a.Invariant tr ∧ a.label tr = aLab a
    | .State_11111 a b _ | .State_111111 a b _ | .Semistate_1111111 a b _ | .State_1111111 a b _
    | .State_11111111 a b _ | .State_111111112 a b _ => abOk a b tr
    | .State_111111111 a b _ _ | .State_1111111111 a b _ _ | .State_1111111112 a b _ _
    | .State_11111111111 a b _ _ | .State_11111111121 a b _ _ | .State_11111111122 a b _ _
    | .State_111111111211 a b _ _ => abOk a b tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_ | State_1 | State_11 | State_111 => trivial
    | State_1111 a _ => exact label_lift hle h.1 h.2
    | _ => exact abOk_later hle h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret a b => abOk a b tr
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

theorem newa_ok : RuleInv newa_0_111 (fun _ _ => (fun a => aLab a, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newa_0_111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newa_0_111]⟩⟩
  intro c hc
  simp only [newa_0_111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := hfr 0 (by decide)
  exact label_lift hle hi hl⟩

theorem newb_ok : RuleInv newb_0_1111 (fun _ _ => (fun b => bLab b, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newb_0_1111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newb_0_1111]⟩⟩
  intro c hc
  simp only [newb_0_1111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := hfr 0 (by decide)
  have h1 := label_lift hle h.1 h.2
  have h2 := label_lift hle hi hl
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩⟩

theorem secret_ok : RuleInv eventSecretab_0_11111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventSecretab_0_11111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventSecretab_0_11111, List.mem_singleton] at ha
    subst ha
    exact h
  · intro c hc
    simp only [eventSecretab_0_11111, List.mem_singleton] at hc
    subst hc
    exact abOk_later hle h⟩

/-- A corrupt label flows to `pub`. -/
theorem canFlow_of_corrupt {L : Label} {tr : ExecTrace} (h : L.IsCorrupt tr) : L.CanFlow Label.pub tr :=
  fun _ hle _ => L.isCorrupt_mono _ _ hle h

/-- **`out(a)`**: its step read the state that makes `a` corrupt. -/
theorem outa_ok : RuleInvP outa_0_1111111111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outa_0_1111111111]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outa_0_1111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outa_0_1111111111, List.mem_singleton] at hc
    subst hc
    exact abOk_later hle h
  · intro m hm
    simp only [outa_0_1111111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hi, hl, -, -⟩ := abOk_later hle h
    refine ⟨hi, ?_⟩
    rw [hl]
    exact canFlow_of_corrupt ⟨_, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩, ⟨_, _, _, rfl⟩,
      Label.isCorrupt_pub _⟩⟩

/-- **`out(b)`**: its step read the state that makes `b` corrupt. -/
theorem outb_ok : RuleInvP outb_0_11111111121 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outb_0_11111111121]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outb_0_11111111121, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outb_0_11111111121, List.mem_singleton] at hc
    subst hc
    exact abOk_later hle h
  · intro m hm
    simp only [outb_0_11111111121, List.mem_singleton] at hm
    subst hm
    obtain ⟨-, -, hi, hl⟩ := abOk_later hle h
    refine ⟨hi, ?_⟩
    rw [hl]
    exact canFlow_of_corrupt ⟨_, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩, ⟨_, _, _, rfl⟩,
      Label.isCorrupt_pub _⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, RuleInv.toP (by pass Init)⟩
  · exact ⟨_, RuleInv.toP (by pass inx_0_)⟩
  · exact ⟨_, RuleInv.toP (by pass insertstorex_0_1)⟩
  · exact ⟨_, RuleInv.toP (by pass eventSetStorex_0_11)⟩
  · exact ⟨_, newa_ok.toP⟩
  · exact ⟨_, newb_ok.toP⟩
  · exact ⟨_, secret_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_1_111111)⟩
  · exact ⟨_, RuleInv.toP (by pass P_0_1111111)⟩
  · exact ⟨_, RuleInv.toP (by pass lookupstoreasv_0_11111111)⟩
  · exact ⟨_, RuleInv.toP (by pass lookupstoreasv_1_11111111)⟩
  · exact ⟨_, RuleInv.toP (by pass ifvleft_0_111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass ifvleft_1_111111111)⟩
  · exact ⟨_, outa_ok⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_11111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass ifvright_0_1111111112)⟩
  · exact ⟨_, RuleInv.toP (by pass ifvright_1_1111111112)⟩
  · exact ⟨_, outb_ok⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111111111211)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_11111111122)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111111112)⟩

/-! ## The lemmas -/

-- helpers on actions, known values and labels (design document §16)
#tamarin_proof_kit

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init inx_0_ insertstorex_0_1 eventSetStorex_0_11 newa_0_111 newb_0_1111 eventSecretab_0_11111 p_0_111111 p_1_111111 P_0_1111111 lookupstoreasv_0_11111111 lookupstoreasv_1_11111111 ifvleft_0_111111111 ifvleft_1_111111111 outa_0_1111111111 p_0_11111111111 ifvright_0_1111111112 ifvright_1_1111111112 outb_0_11111111121 p_0_111111111211 p_0_11111111122 p_0_111111112

/-- **The state before `out(a)`** comes after a lookup of `left()`: `Insert(store, left())` was
    logged (`set_in`). -/
theorem insert_left {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hin : set_in (build es))
    (heq : predicate_eq (build es)) {u : Nat} {a b v x : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.State_1111111111 a b v x)))) :
    ∃ t, ActionAt (build es) t (LAction.user (Action.Insert (app sig "store" []) (app sig "left" []))) := by
  obtain ⟨pE, σE, hsE, hE, rfl, -, -, -, -⟩ := origin_State_1111111111 hes hu
  have hv := heq _ _ _ (step_act trace_disjoint hE 0 rfl)
  obtain ⟨w, -, hw, -⟩ := step_prem hE 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, -, -, hvL, -⟩ := origin_State_111111111 hes hw
  obtain ⟨t, ⟨ht, -⟩, -⟩ := hin _ _ _ (step_act trace_disjoint hL 0 rfl)
  rw [hvL, hv] at ht
  exact ⟨t, ht⟩

/-- **The state before `out(b)`** comes after a lookup of `right()`: `Insert(store, right())` was
    logged (`set_in`). -/
theorem insert_right {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hin : set_in (build es))
    (heq : predicate_eq (build es)) {u : Nat} {a b v x : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.State_11111111121 a b v x)))) :
    ∃ t, ActionAt (build es) t (LAction.user (Action.Insert (app sig "store" []) (app sig "right" []))) := by
  obtain ⟨pE, σE, hsE, hE, rfl, -, -, -, -⟩ := origin_State_11111111121 hes hu
  have hv := heq _ _ _ (step_act trace_disjoint hE 0 rfl)
  obtain ⟨w, -, hw, -⟩ := step_prem hE 0 rfl
  obtain ⟨pF, σF, hsF, hF, rfl, -, -, hvF, -⟩ := origin_State_1111111112 hes hw
  obtain ⟨w', -, hw', -⟩ := step_prem hF 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, -, -, hvL, -⟩ := origin_State_111111111 hes hw'
  obtain ⟨t, ⟨ht, -⟩, -⟩ := hin _ _ _ (step_act trace_disjoint hL 0 rfl)
  rw [hvL, hvF, hv] at ht
  exact ⟨t, ht⟩

/-- **The insert runs once**: it consumes the `State_1(x)` of the input after `Init`, which runs
    once (`single_session`); two steps of it insert the same value. -/
theorem insert_once {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) {p1 p2 : List (Entry Fact Action)} {σ1 σ2 : insertstorex_0_1.Vars}
    {hs1 hs2 : List Nat} (h1 : StepAt rules es p1 insertstorex_0_1 σ1 hs1)
    (h2 : StepAt rules es p2 insertstorex_0_1 σ2 hs2) : σ1.«x.1» = σ2.«x.1» := by
  obtain ⟨u1, -, hu1, hl1⟩ := step_prem h1 0 rfl
  obtain ⟨u2, -, hu2, hl2⟩ := step_prem h2 0 rfl
  obtain ⟨pN1, σN1, hsN1, hN1, rfl, -⟩ := origin_State_1 hes hu1
  obtain ⟨pN2, σN2, hsN2, hN2, rfl, -⟩ := origin_State_1 hes hu2
  obtain ⟨v1, -, hv1, hlv1⟩ := step_prem hN1 0 rfl
  obtain ⟨v2, -, hv2, hlv2⟩ := step_prem hN2 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl⟩ := origin_State_ hes hv1
  obtain ⟨pI2, σI2, hsI2, hI2, rfl⟩ := origin_State_ hes hv2
  have e := hss _ _ ⟨step_act trace_disjoint hI1 0 rfl, step_act trace_disjoint hI2 0 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hlv1
  have eN := (same_step_consume rule_names_nodup hl hN1 hN2 (hlv1 rfl) (hlv2 rfl)).1
  rw [show pN1.length + inx_0_.nFresh + 1 + 0 = pN2.length + inx_0_.nFresh + 1 + 0 by omega] at hu1
  have := entry_fact_eq rfl hu1 hu2
  simpa using this

/-- Two logged inserts insert the same value. -/
theorem insert_eq {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) {t1 t2 : Nat} {s1 s2 y1 y2 : Bytes}
    (h1 : ActionAt (build es) t1 (LAction.user (Action.Insert s1 y1)))
    (h2 : ActionAt (build es) t2 (LAction.user (Action.Insert s2 y2))) : y1 = y2 := by
  obtain ⟨p1, r1, σ1, hs1, hst1, rfl, ha1⟩ := act_step trace_disjoint hes h1
  rule_cases mem_rules hst1.mem at ha1
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, ha2⟩ := act_step trace_disjoint hes h2
  rule_cases mem_rules hst2.mem at ha2
  simp only [insertstorex_0_1, List.mem_singleton, Action.Insert.injEq] at ha1 ha2
  rw [ha1.2, ha2.2]
  exact insert_once hes hl hss hst1 hst2

/-- `left() ≠ right()`. -/
theorem left_ne_right : app sig "left" [] ≠ app sig "right" [] := by
  rw [app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)]
  intro h
  exact absurd (node_inj h).1 (by decide)

/-- **`K(x)` for the first secret of `Secret(x, y)`**: the state before `out(x)` is stored. -/
theorem known_a {trP : ProofTrace} (hinv : trP.Invariant) {i j : Nat} {x y : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Secret x y))) (hj : ActionAt trP.erase j (LAction.K x : LAction Action)) :
    ∃ f, Stored trP.erase f ∧ ∃ b v x', f = Fact.State_1111111111 x b v x' := by
  obtain ⟨ri, hri, hmem⟩ := hi
  have hab : abOk x y (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hxi, hxc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hxi),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hab.1), hab.2.1] at hxc
  obtain ⟨f, hf, hp, -⟩ := hxc
  exact ⟨f, hf, hp⟩

/-- **`K(y)` for the second secret of `Secret(x, y)`**: the state before `out(y)` is stored. -/
theorem known_b {trP : ProofTrace} (hinv : trP.Invariant) {i k : Nat} {x y : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Secret x y))) (hk : ActionAt trP.erase k (LAction.K y : LAction Action)) :
    ∃ f, Stored trP.erase f ∧ ∃ a v x', f = Fact.State_11111111121 a y v x' := by
  obtain ⟨ri, hri, hmem⟩ := hi
  have hab : abOk x y (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hyi, hyc⟩ := known_corrupt hinv hk
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hyi),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hab.2.2.1), hab.2.2.2] at hyc
  obtain ⟨f, hf, hp, -⟩ := hyc
  exact ⟨f, hf, hp⟩

theorem exclusive_secrets_proof : exclusive_secrets := by
  intro tr h hlin hres ⟨i, j, k, x, y, ⟨hi, hj⟩, hk⟩
  obtain ⟨hin, -, heq, -, hss, -⟩ := hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨f, ⟨u, hu⟩, b, v, x', rfl⟩ := known_a hinv hi hj
  obtain ⟨f', ⟨u', hu'⟩, a, v', x'', rfl⟩ := known_b hinv hi hk
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  rw [hes_eq] at hin heq hss hu hu' hlin
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨t1, ht1⟩ := insert_left hes hin heq (es_of_build_at trace_disjoint hu)
  obtain ⟨t2, ht2⟩ := insert_right hes hin heq (es_of_build_at trace_disjoint hu')
  exact left_ne_right (insert_eq hes hl hss ht1 ht2)

theorem sanity_proof : sanity := by
  intro tr h hlin hres i j k x y z ⟨⟨hi, hj⟩, hk⟩
  obtain ⟨hin, -, heq, -, hss, -⟩ := hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨f, ⟨u, hu⟩, b, v, x', rfl⟩ := known_a hinv hi hj
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  rw [hes_eq] at hin heq hss hu hlin hk
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨t1, ht1⟩ := insert_left hes hin heq (es_of_build_at trace_disjoint hu)
  obtain ⟨pS, rS, σS, hsS, hS, rfl, haS⟩ := act_step trace_disjoint hes hk
  rule_cases mem_rules hS.mem at haS
  simp only [eventSetStorex_0_11, List.mem_singleton, Action.SetStore.injEq] at haS
  obtain ⟨w, -, hw, -⟩ := step_prem hS 0 rfl
  obtain ⟨pI, σI, hsI, hI, rfl, hzI⟩ := origin_State_11 hes hw
  rw [haS, ← hzI]
  exact (insert_eq hes hl hss (step_act trace_disjoint hI 0 rfl) ht1)

end ExclusiveSecrets
