/-
  Design document §16 (D70): `TalliedAsRecorded`, `indivVerif` of
  `examples/csf20-disputeResolution/mixvote_ShHh.spthy`, without
  hypotheses.

  The auditor `A_1` reads the bulletin board `'BB'` over the authentic channel: the ballot and the vote
  from the single `BB` step (`OneSetup`, `Linear`), whose actions `BB_rec` and `BB_tal` record them,
  and `spkD` from `Setup`, which logs `BB_pskDs`; the server posts under its own name `'S'`. Its
  patterns and `VerifyA2` give the witnesses.
-/
import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace mixvote_ShHh

#tamarin_disjointness

theorem pair_node (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair_node, pair_node] at h; simpa using (node_inj h).2

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) : a = d ∧ b = e ∧ c = f := by
  have h' : ⟪a, ⟪b, c⟫⟫ = ⟪d, ⟪e, f⟫⟫ := by
    simpa only [tuple] using h
  obtain ⟨h1, h2⟩ := tuple2_inj h'
  exact ⟨h1, tuple2_inj h2⟩

theorem tag_eq {s s' : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub s', b⟫) : s = s' ∧ a = b := by
  obtain ⟨h1, h2⟩ := tuple2_inj h
  exact ⟨pub_eq_pub.1 h1, h2⟩

theorem verzkp_inj {a b c d a' b' c' d' : Bytes} (h : verzkp(a, b, c, d) = verzkp(a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [TamarinDyLean.app_of_freeSym sig (f := "verzkp") (by decide), TamarinDyLean.app_of_freeSym sig (f := "verzkp") (by decide)] at h
  simpa using (node_inj h).2

section

variable {es : List (Entry Fact Action)}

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

theorem act_in_inst {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hm⟩ := (actionAt_build trace_disjoint es _ _).1 h
  rw [hstep.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact hb

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem inA_outA (hes : ReachableE rules es) {t : Nat} {X m : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X m)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_A X m))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  simp only [ChanIn_A, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.In_A.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hstep 0 (by simp [ChanIn_A])
    simp only [ChanIn_A, List.getElem_cons_zero, Prem.fact] at ht1
    rw [hf.1, hf.2] at ht1
    obtain ⟨pre', r', σ', hs', c', hc', hstep', hf', rfl⟩ := fact_origin hes ht1
    have hm' : _ ∈ _ := List.getElem_mem hc'
    rw [hf'] at hm'
    rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm'; done)
    simp only [ChanOut_A, List.length_cons, List.length_nil] at hc' hf'
    match c', hc' with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Auth.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hstep' 0 (by simp [ChanOut_A])
      simp only [ChanOut_A, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf'.1, hf'.2] at ht2
      exact ⟨t2, ht2⟩

/-- A stored fact of `Setup` only, at index `k`. -/
theorem setup_fact (hes : ReachableE rules es) {t : Nat} {f : Fact}
    (ht : es[t]? = some (.st (.user f)))
    (hf : ∀ r ∈ rules, r ≠ Setup → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 10),
      StepAt rules es pre Setup σ hs ∧ f = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega) ∧
      t = pre.length + Setup.nFresh + 1 + k := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = Setup
  · subst hr
    exact ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf'.symm, rfl⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

/-- The origin of a stored `Out_A(X, <tag, u>)`. -/
theorem outA_origin (hes : ReachableE rules es) {t : Nat} {X : Bytes} {tag : String} {u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub tag, u⟫)))) :
    (∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 10),
      StepAt rules es pre Setup σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : S_1a.Vars) (hs : List Nat) (k : Nat) (hk : k < 6),
      StepAt rules es pre S_1a σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (S_1a.concs σ (freshVec pre.length S_1a.nFresh))[k]'(by simp [S_1a]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : BB.Vars) (hs : List Nat) (k : Nat) (hk : k < 4),
      StepAt rules es pre BB σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (BB.concs σ (freshVec pre.length BB.nFresh))[k]'(by simp [BB]; omega)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  · exact .inl ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf.symm⟩
  · exact .inr (.inl ⟨pre, σ, hs, c, by simpa [S_1a] using hc, hstep, hf.symm⟩)
  · exact .inr (.inr ⟨pre, σ, hs, c, by simpa [BB] using hc, hstep, hf.symm⟩)

theorem not_setup (σ : Setup.Vars) (fr) (k : Nat) (hk : k < 10) (hk6 : k ≠ 6) (hk7 : k ≠ 7) (hk8 : k ≠ 8)
    {X u : Bytes} {tag : String} :
    Fact.Out_A X ⟪pub tag, u⟫ ≠ (Setup.concs σ fr)[k]'(by simp [Setup]; omega) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup]
  | 6, _ => exact absurd rfl hk6
  | 7, _ => exact absurd rfl hk7
  | 8, _ => exact absurd rfl hk8

/-- The server and the `BB` step are `'S'` and `'BB'`, the auditor's board `'BB'`. -/
theorem s1a_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_1a.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_1a σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_1a])
  simp only [S_1a, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 9, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S0.injEq] at hf
    exact hf.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf

theorem a1_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_1 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_1])
  simp only [A_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 2, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_A0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf

theorem setup_unique (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)} {σ σ' : Setup.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p Setup σ hs) (h' : StepAt rules es p' Setup σ' hs') :
    p.length = p'.length := by
  have e1 := act_of_step h (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step h' (a := Action.Setup) (by simp [Setup])
  have := hos _ _ ⟨e1, e2⟩
  simp only [Setup] at this
  omega

theorem bb_state {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre BB σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, σ.spkDa, σ.pkS, σ.Ha⟫))) ∧
      (BB.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [BB] using this
  match hs, hln with
  | [t, t1, t2, t3, t4], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [BB]))
    simp only [BB, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, BB, Prem.isLinear]⟩

theorem bb_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := bb_state h
  obtain ⟨t', ht', hlt'⟩ := bb_state h'
  have hns : ∀ r ∈ rules, r ≠ Setup → ∀ (σ : r.Vars) fr (X y : Bytes), Fact.AgSt_BB0 X y ∉ r.concs σ fr := by
    intro r hr hne σ fr X y hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := setup_fact hes ht' (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  have hk5 : k = 5 := by
    match k, hk with
    | 5, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf
  have hk5' : k' = 5 := by
    match k', hk' with
    | 5, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf'
  subst hk5 hk5'
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [BB] at this
  omega

end

theorem TalliedAsRecorded_proof : TalliedAsRecorded := by
  rintro tr h hlin ⟨-, -, -, -, hos, -⟩ A a spkD p votes ballots bPrimes sk xa ra ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h6
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.VerifyA2.injEq, reduceCtorEq, false_or] at hm
  have e1 := act_in_inst hst h1
  have e3 := act_in_inst hst h3
  have e4 := act_in_inst hst h4
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_spkDSG.injEq, Action.Learn_A_Vs.injEq,
    Action.Learn_A_Bs.injEq, reduceCtorEq, false_or] at e1 e3 e4
  have hspk := (tag_eq e1.2).2
  have hvotes := (tag_eq e3.2).2
  have hballots := (tag_eq e4.2).2
  obtain ⟨-, hpa, hva, -⟩ := verzkp_inj hm.2
  simp only [tuple] at hpa hva
  have hBB := a1_board hes hst
  have hBBnS : pub "S" ≠ σ.BB := by rw [hBB]; intro he; exact absurd (pub_eq_pub.1 he) (by decide)
  -- the ballot, from the `BB` step
  obtain ⟨t1, -, ht1⟩ := prem_get hst 1 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨t1', ht1'⟩ := inA_outA hes ht1
  obtain ⟨pb1, σb1, hsb1, hb1, hX1, hu1⟩ : ∃ (pb : List (Entry Fact Action)) (σb : BB.Vars) (hsb : List Nat),
      StepAt rules es pb BB σb hsb ∧ σ.BB = σb.BB ∧ sg(σ.bPrimea, σ.sskDa) = σb.ba := by
    rcases outA_origin hes ht1' with ⟨q, σq, hsq, k, hk, hq, hf⟩ | ⟨q, σq, hsq, k, hk, hq, hf⟩ |
      ⟨q, σq, hsq, k, hk, hq, hf⟩
    · match k, hk with
      | 6, _ | 7, _ | 8, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
    · match k, hk with
      | 0, _ | 1, _ => simp [S_1a] at hf
      | 2, _ | 3, _ | 4, _ | 5, _ =>
        simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (hf.1.trans (s1a_agent hes hq)).symm hBBnS
    · match k, hk with
      | 0, _ =>
        simp only [BB, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact ⟨q, σq, hsq, hq, hf.1, (tag_eq hf.2).2⟩
      | 1, _ | 2, _ | 3, _ =>
        simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
  -- the vote, from the `BB` step
  obtain ⟨t3, -, ht3⟩ := prem_get hst 3 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht3
  obtain ⟨t3', ht3'⟩ := inA_outA hes ht3
  obtain ⟨pb3, σb3, hsb3, hb3, hu3⟩ : ∃ (pb : List (Entry Fact Action)) (σb : BB.Vars) (hsb : List Nat),
      StepAt rules es pb BB σb hsb ∧ σ.va = σb.va := by
    rcases outA_origin hes ht3' with ⟨q, σq, hsq, k, hk, hq, hf⟩ | ⟨q, σq, hsq, k, hk, hq, hf⟩ |
      ⟨q, σq, hsq, k, hk, hq, hf⟩
    · match k, hk with
      | 6, _ | 7, _ | 8, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
    · match k, hk with
      | 0, _ | 1, _ => simp [S_1a] at hf
      | 2, _ | 3, _ | 4, _ | 5, _ =>
        simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (hf.1.trans (s1a_agent hes hq)).symm hBBnS
    · match k, hk with
      | 2, _ =>
        simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact ⟨q, σq, hsq, hq, (tag_eq hf.2).2⟩
      | 0, _ | 1, _ | 3, _ =>
        simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
  have hp13 := bb_unique hes hl hos hb1 hb3
  have e2 := hb1.conc_eq hb3 hp13 2 (by simp [BB]) (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at e2
  have hv13 : σb1.va = σb3.va := (tag_eq e2.2).2
  -- `spkD`, from `Setup`
  obtain ⟨t5, -, ht5⟩ := prem_get hst 5 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht5
  obtain ⟨t5', ht5'⟩ := inA_outA hes ht5
  obtain ⟨b2, hb2⟩ : ∃ b2, ActionAt (build es) b2 (LAction.user (Action.BB_pskDs σ.BB
      ⟪pub "spkD", pk(σ.sskDa)⟫)) := by
    rcases outA_origin hes ht5' with ⟨q, σq, hsq, k, hk, hq, hf⟩ | ⟨q, σq, hsq, k, hk, hq, hf⟩ |
      ⟨q, σq, hsq, k, hk, hq, hf⟩
    · match k, hk with
      | 6, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        obtain ⟨hX, hu⟩ := hf
        rw [hX, hu]
        exact ⟨_, act_of_step hq (by simp [Setup])⟩
      | 7, _ | 8, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
    · match k, hk with
      | 0, _ | 1, _ => simp [S_1a] at hf
      | 2, _ | 3, _ | 4, _ | 5, _ =>
        simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (hf.1.trans (s1a_agent hes hq)).symm hBBnS
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
  refine ⟨pb1.length + BB.nFresh, σ.BB, ra, σ.sskDa, b2, ?_, ?_, by rw [hspk]; exact hb2, hspk, ?_⟩
  · rw [hballots, hX1, hu1]; exact act_of_step hb1 (by simp [BB])
  · rw [hvotes, hX1, hu3, ← hv13]; exact act_of_step hb1 (by simp [BB])
  · rw [hballots, ← hpa, hvotes, hva]

/-! ## `indivVerif_b` -/

theorem tuple_cons' (x y : Bytes) (rest : List Bytes) :
    tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple_tail {x x' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
    (h : tuple sig (x :: r) = tuple sig (x' :: r')) : x = x' ∧ tuple sig r = tuple sig r' := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨y', ys', rfl⟩ := List.exists_cons_of_ne_nil hr'
  rw [tuple_cons', tuple_cons'] at h
  simpa using (node_inj h).2

/-- The third component of two tuples of at least four components. -/
theorem third_eq {a b c a' b' c' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
    (h : tuple sig (a :: b :: c :: r) = tuple sig (a' :: b' :: c' :: r')) : c = c' :=
  (tuple_tail hr hr' (tuple_tail (by simp) (by simp) (tuple_tail (by simp) (by simp) h).2).2).1

section Voter

variable {es : List (Entry Fact Action)}

theorem only_rule_fact (hes : ReachableE rules es) {t : Nat} {f : Fact} (r0 : Rule Fact Action)
    (ht : es[t]? = some (.st (.user f))) (hf : ∀ r ∈ rules, r ≠ r0 → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : r0.Vars) (hs : List Nat) (k : Nat)
      (hk : k < (r0.concs σ (freshVec pre.length r0.nFresh)).length),
      StepAt rules es pre r0 σ hs ∧ f = (r0.concs σ (freshVec pre.length r0.nFresh))[k] := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = r0
  · subst hr
    exact ⟨pre, σ, hs, c, hc, hstep, hf'.symm⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

theorem h0_bb (hes : ReachableE rules es) {t : Nat} {X d p bb v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H0 X ⟪d, p, bb, v⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    exact third_eq (by simp) (by simp) hf.2
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf

theorem h1_bb (hes : ReachableE rules es) {t : Nat} {X d p bb v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H1 X ⟪d, p, bb, v⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_1, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf
    obtain ⟨t', -, ht'⟩ := prem_get hq 0 (by simp [H_1])
    simp only [H_1, List.getElem_cons_zero, Prem.fact] at ht'
    rw [third_eq (by simp) (by simp) hf.2]
    exact h0_bb hes ht'
  | 1, _ => simp [H_1] at hf

theorem h2_bb (hes : ReachableE rules es) {t : Nat} {X d p bb v b : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H2 X ⟪d, p, bb, v, b⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_2 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_2, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf
    obtain ⟨t', -, ht'⟩ := prem_get hq 0 (by simp [H_2])
    simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht'
    rw [third_eq (by simp) (by simp) hf.2]
    exact h1_bb hes ht'
  | 1, _ => simp [H_2] at hf

theorem h3_bb (hes : ReachableE rules es) {t : Nat} {X d p bb v b c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H3 X ⟪d, p, bb, v, b, c⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_3 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_3, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_3, List.getElem_cons_zero, Fact.AgSt_H3.injEq] at hf
    obtain ⟨t', -, ht'⟩ := prem_get hq 0 (by simp [H_3])
    simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht'
    rw [third_eq (by simp) (by simp) hf.2]
    exact h2_bb hes ht'

end Voter

/-- `indivVerif_b` of the thesis's copy (not a lemma of this theory): a ballot that the voter verified
    is on the board. -/
def indivVerif_b' : Prop :=
  AllTraces Action transition Restrictions fun tr =>
    ∀ (H b : Bytes) (j : Nat), ActionAt tr j (LAction.user (Action.Verify H b b)) →
      ∃ BB l, ActionAt tr l (LAction.user (Action.BB_rec BB ⟪pub "b", b⟫))

theorem indivVerif_b'_proof : indivVerif_b' := by
  rintro tr h hlin - H b j hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  simp only [H_4, List.mem_cons, List.not_mem_nil, or_false, Action.Verify.injEq, reduceCtorEq, false_or] at hm
  obtain ⟨-, -, hba⟩ := hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_4])
  simp only [H_4, List.getElem_cons_zero, Prem.fact] at ht0
  have hBB := h3_bb hes ht0
  have hBBnS : pub "S" ≠ σ.BB := by rw [hBB]; intro he; exact absurd (pub_eq_pub.1 he) (by decide)
  obtain ⟨t, -, ht⟩ := prem_get hst 1 (by simp [H_4])
  simp only [H_4, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  rcases outA_origin hes ht' with ⟨q, σq, hsq, k, hk, hq, hf⟩ | ⟨q, σq, hsq, k, hk, hq, hf⟩ |
    ⟨q, σq, hsq, k, hk, hq, hf⟩
  · match k, hk with
    | 6, _ | 7, _ | 8, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
  · match k, hk with
    | 0, _ | 1, _ => simp [S_1a] at hf
    | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (hf.1.trans (s1a_agent hes hq)).symm hBBnS
  · match k, hk with
    | 0, _ =>
      simp only [BB, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      refine ⟨σq.BB, q.length + BB.nFresh, ?_⟩
      rw [hba, (tag_eq hf.2).2]
      exact act_of_step hq (by simp [BB])
    | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)


/-! ## `indivVerif_v` -/

theorem tuple_inj' : ∀ {xs ys : List Bytes}, xs.length = ys.length → tuple sig xs = tuple sig ys → xs = ys
  | [], [], _, _ => rfl
  | [x], [y], _, h => by simpa [tuple] using h
  | x :: x' :: xs, y :: y' :: ys, hl, h => by
    obtain ⟨h1, h2⟩ := tuple_tail (by simp) (by simp) h
    have := tuple_inj' (xs := x' :: xs) (ys := y' :: ys) (by simpa using hl) h2
    rw [h1, this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _ => by simp at hl

section Ballot

variable {es : List (Entry Fact Action)}

theorem inS_outS (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_S A B x)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_S A B x))) := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes ChanIn_S ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [ChanIn_S, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_S, List.getElem_cons_zero, Fact.In_S.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_S])
    simp only [ChanIn_S, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_S ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
    simp only [ChanOut_S, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_S, List.getElem_cons_zero, Fact.Sec.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_S])
      simp only [ChanOut_S, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2.1, hf.2.2, hf'.1, hf'.2.1, hf'.2.2]
      exact ⟨t2, ht2⟩

/-- An `H_1` step: the voter `'H1'` with the device `'D1'` and `Setup`'s vote. -/
theorem h1_agents (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_1 σ hs) :
    σ.H = pub "H1" ∧ σ.D = pub "D1" ∧ ∃ q σq hsq, StepAt rules es q Setup σq hsq ∧ σ.v = σq.v1 := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_1])
  simp only [H_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    have := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq, and_true] at this
    exact ⟨hf.1, this.1, q, σq, hsq, hq, this.2.2.2⟩
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf

/-- A `D_1` step: the device `'D1'` of the voter `'H1'`. -/
theorem d1_agents (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : D_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre D_1 σ hs) : σ.D = pub "D1" ∧ σ.H = pub "H1" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [D_1])
  simp only [D_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 1, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    exact ⟨hf.1, (tuple_tail (by simp) (by simp) hf.2).1⟩
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf

/-- A stored `Out_S(A, B, x)`: from `H_1` or `D_1`. -/
theorem outS_origin (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_S A B x)))) :
    (∃ pre σ hs, StepAt rules es pre H_1 σ hs ∧ A = σ.H ∧ B = σ.D ∧ x = σ.v) ∨
    (∃ pre σ hs, StepAt rules es pre D_1 σ hs ∧ A = σ.D ∧ B = σ.H ∧
      x = sg(encp(σ.v, (freshVec pre.length D_1.nFresh)[0], σ.pkS), σ.sskD)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  · simp only [H_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_S.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1.symm, hf.2.1.symm, hf.2.2.symm⟩
  · simp only [D_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Out_S.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1.symm, hf.2.1.symm, hf.2.2.symm⟩

/-- The ballot that the voter holds in its state `AgSt_H3` came from its device over the secure
    channel. -/
theorem h3_ballot (hes : ReachableE rules es) {t : Nat} {X d p bb v b c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H3 X ⟪d, p, bb, v, b, c⟫)))) :
    ∃ t' : Nat, es[t']? = some (.st (.user (Fact.In_S (pub "D1") (pub "H1") b))) := by
  obtain ⟨q3, σ3, hs3, k3, hk3, hq3, hf3⟩ := only_rule_fact hes H_3 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_3, List.length_cons, List.length_nil] at hk3
  match k3, hk3 with
  | 0, _ =>
    simp only [H_3, List.getElem_cons_zero, Fact.AgSt_H3.injEq] at hf3
    have e3 := tuple_inj' (by simp) hf3.2
    simp only [List.cons.injEq, and_true] at e3
    obtain ⟨t2, -, ht2⟩ := prem_get hq3 0 (by simp [H_3])
    simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht2
    obtain ⟨q2, σ2, hs2, k2, hk2, hq2, hf2⟩ := only_rule_fact hes H_2 ht2 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
    simp only [H_2, List.length_cons, List.length_nil] at hk2
    match k2, hk2 with
    | 0, _ =>
      simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf2
      have e2 := tuple_inj' (by simp) hf2.2
      simp only [List.cons.injEq, and_true] at e2
      obtain ⟨t1, -, ht1⟩ := prem_get hq2 0 (by simp [H_2])
      simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht1
      obtain ⟨u, -, hu⟩ := prem_get hq2 1 (by simp [H_2])
      simp only [H_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu
      obtain ⟨q1, σ1, hs1, k1, hk1, hq1, hf1⟩ := only_rule_fact hes H_1 ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
      simp only [H_1, List.length_cons, List.length_nil] at hk1
      match k1, hk1 with
      | 0, _ =>
        simp only [H_1, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf1
        have e1 := tuple_inj' (by simp) hf1.2
        simp only [List.cons.injEq, and_true] at e1
        obtain ⟨hH, hD, -⟩ := h1_agents hes hq1
        rw [← e2.2.2.2.2, ← e3.2.2.2.2.1, e1.1, hf1.1, hD, hH] at hu
        exact ⟨u, hu⟩
      | 1, _ => simp [H_1] at hf1
    | 1, _ => simp [H_2] at hf2

end Ballot

theorem indivVerif_proof : indivVerif := by
  rintro tr h hlin hR H v i b j ⟨hi, hj⟩
  obtain ⟨BB', l, hrec⟩ := indivVerif_b'_proof tr h hlin hR H b j hj
  obtain ⟨-, -, -, -, hos, -⟩ := hR
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  -- the ballot the voter verified
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  simp only [H_4, List.mem_cons, List.not_mem_nil, or_false, Action.Verify.injEq, reduceCtorEq, false_or] at hm
  obtain ⟨-, hb, -⟩ := hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_4])
  simp only [H_4, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨u, hu⟩ := h3_ballot hes ht0
  obtain ⟨u', hu'⟩ := inS_outS hes hu
  rcases outS_origin hes hu' with ⟨p1, σ1, hs1, hq1, hA, -⟩ | ⟨pd, σd, hsd, hqd, -, -, hbd⟩
  · rw [(h1_agents hes hq1).1] at hA; exact absurd (pub_eq_pub.1 hA) (by decide)
  -- the vote that the device received
  obtain ⟨w, -, hw⟩ := prem_get hqd 1 (by simp [D_1])
  simp only [D_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hw
  obtain ⟨w', hw'⟩ := inS_outS hes hw
  obtain ⟨hdD, hdH⟩ := d1_agents hes hqd
  obtain ⟨p1, σ1, hs1, hq1, hv1⟩ : ∃ (p1 : List (Entry Fact Action)) (σ1 : H_1.Vars) (hs1 : List Nat),
      StepAt rules es p1 H_1 σ1 hs1 ∧ σd.v = σ1.v := by
    rcases outS_origin hes hw' with ⟨p1, σ1, hs1, hq1, -, -, hv1⟩ | ⟨pd', σd', hsd', hqd', hA', -, -⟩
    · exact ⟨p1, σ1, hs1, hq1, hv1⟩
    · rw [hdH, (d1_agents hes hqd').1] at hA'; exact absurd (pub_eq_pub.1 hA') (by decide)
  -- the voter's vote
  obtain ⟨pv, r', σv, hsv, hstv, -, hmv⟩ := step_of hes hi
  rcases mem_rules hstv.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmv; done)
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false, Action.Vote.injEq, reduceCtorEq, false_or] at hmv
  obtain ⟨-, -, q, σq, hsq, hq, hvq⟩ := h1_agents hes hq1
  obtain ⟨-, -, q', σq', hsq', hq', hvq'⟩ := h1_agents hes hstv
  have e0 := hq.conc_eq hq' (setup_unique hos hq hq') 0 (by simp [Setup]) (by simp [Setup])
  simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq, true_and] at e0
  have e0' := tuple_inj' (by simp) e0
  simp only [List.cons.injEq, and_true, true_and] at e0'
  refine ⟨BB', l, (freshVec pd.length D_1.nFresh)[0], σd.pkS, σd.sskD, hrec, ?_⟩
  rw [hb, hbd, hv1, hvq, e0', ← hvq', ← hmv.2]

/-! ## TimelyP -/

section Timely

variable {es : List (Entry Fact Action)}

theorem s1a_state {pre : List (Entry Fact Action)} {σ : S_1a.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre S_1a σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_S0 σ.S ⟪σ.skS, pk(σ.sskDa)⟫))) ∧
      (S_1a.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [S_1a] using this
  match hs, hln with
  | [t, t1], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [S_1a]))
    simp only [S_1a, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, S_1a, Prem.isLinear]⟩

/-- **One server step**: it consumes the state that the single `Setup` stores. -/
theorem s1a_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : S_1a.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p S_1a σ hs) (h' : StepAt rules es p' S_1a σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := s1a_state h
  obtain ⟨t', ht', hlt'⟩ := s1a_state h'
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := setup_fact hes ht' (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  have hk9 : k = 9 := by
    match k, hk with
    | 9, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf
  have hk9' : k' = 9 := by
    match k', hk' with
    | 9, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf'
  subst hk9 hk9'
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [S_1a] at this
  omega

theorem bb_agents (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (h : StepAt rules es pre BB σ hs) : σ.BB = pub "BB" ∧ σ.S = pub "S" := by
  obtain ⟨t, ht, -⟩ := bb_state h
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  match k, hk with
  | 5, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_BB0.injEq] at hf
    exact ⟨hf.1, (tuple_tail (by simp) (by simp) hf.2).1⟩
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Setup] at hf

end Timely

theorem TimelyP_proof : TimelyP := by
  rintro tr h hlin ⟨hHP, hPS, -, -, hos, -⟩ H b i j ⟨hi, hj, -⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  refine .inl ?_
  -- the voter sends the ballot to the proxy over the reliable channel
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of hes hi
  rcases mem_rules hst2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm2; done)
  simp only [H_2, List.mem_cons, List.not_mem_nil, or_false, Action.Ballot.injEq, reduceCtorEq, false_or] at hm2
  obtain ⟨k, hk⟩ := hHP _ _ _ _ (act_of_step hst2 (a := Action.Send_R_HP σ2.H σ2.P σ2.b) (by simp [H_2]))
  -- the proxy forwards it to the server
  obtain ⟨pp, rp, σp, hsp, hstp, rfl, hmp⟩ := step_of hes hk
  rcases mem_rules hstp.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmp; done)
  simp only [P, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_HP.injEq, reduceCtorEq,
    false_or] at hmp
  obtain ⟨k', hk'⟩ := hPS _ _ _ _ (act_of_step hstp (a := Action.Send_R_PS σp.P σp.S σp.b) (by simp [P]))
  -- the server received it
  obtain ⟨ps, rs, σs, hss, hsts, rfl, hms⟩ := step_of hes hk'
  rcases mem_rules hsts.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hms; done)
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_PS.injEq, reduceCtorEq,
    false_or] at hms
  -- the `BB` step (it logged `End`) read the server's ballots
  obtain ⟨pb, rb, σb, hsb, hstb, rfl, hmb⟩ := step_of hes hj
  rcases mem_rules hstb.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmb; done)
  obtain ⟨u, -, hu⟩ := prem_get hstb 1 (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu
  obtain ⟨u', hu'⟩ := inA_outA hes hu
  obtain ⟨hbBB, hbS⟩ := bb_agents hes hstb
  rcases outA_origin hes hu' with ⟨q, σq, hsq, kk, hkk, hq, hf⟩ | ⟨q, σq, hsq, kk, hkk, hq, hf⟩ |
    ⟨q, σq, hsq, kk, hkk, hq, hf⟩
  · match kk, hkk with
    | 6, _ | 7, _ | 8, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
  · match kk, hkk with
    | 2, _ =>
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      have e := hsts.conc_eq hq (s1a_unique hes hl hos hsts hq) 2 (by simp [S_1a]) (by simp [S_1a])
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at e
      refine ⟨σb.BB, pb.length + BB.nFresh, ?_⟩
      rw [hm2.2, hmp.2.2, hms.2.2, (tag_eq e.2).2, ← (tag_eq hf.2).2]
      exact act_of_step hstb (by simp [BB])
    | 0, _ | 1, _ => simp [S_1a] at hf
    | 3, _ | 4, _ | 5, _ =>
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match kk, hkk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      rw [hbS, (bb_agents hes hq).1] at hf
      exact absurd (pub_eq_pub.1 hf.1) (by decide)

/-! ## VoterC -/

section VoterCore

variable {es : List (Entry Fact Action)}

/-- **The ballot of a voter's `H_2` step is the one that the `BB` step posts** (honest server,
    reliable channels). -/
theorem ballot_posted (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    (hHP : Chan_R_HP (build es)) (hPS : Chan_R_PS (build es))
    {p2 pb : List (Entry Fact Action)} {σ2 : H_2.Vars} {σb : BB.Vars} {hs2 hsb : List Nat}
    (hst2 : StepAt rules es p2 H_2 σ2 hs2) (hstb : StepAt rules es pb BB σb hsb) : σb.ba = σ2.b := by
  obtain ⟨k, hk⟩ := hHP _ _ _ _ (act_of_step hst2 (a := Action.Send_R_HP σ2.H σ2.P σ2.b) (by simp [H_2]))
  obtain ⟨pp, rp, σp, hsp, hstp, rfl, hmp⟩ := step_of hes hk
  rcases mem_rules hstp.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hmp; done)
  simp only [P, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_HP.injEq, reduceCtorEq,
    false_or] at hmp
  obtain ⟨k', hk'⟩ := hPS _ _ _ _ (act_of_step hstp (a := Action.Send_R_PS σp.P σp.S σp.b) (by simp [P]))
  obtain ⟨ps, rs, σs, hss, hsts, rfl, hms⟩ := step_of hes hk'
  rcases mem_rules hsts.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hms; done)
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false, Action.Receive_R_PS.injEq, reduceCtorEq,
    false_or] at hms
  obtain ⟨u, -, hu⟩ := prem_get hstb 1 (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu
  obtain ⟨u', hu'⟩ := inA_outA hes hu
  obtain ⟨hbBB, hbS⟩ := bb_agents hes hstb
  rcases outA_origin hes hu' with ⟨q, σq, hsq, kk, hkk, hq, hf⟩ | ⟨q, σq, hsq, kk, hkk, hq, hf⟩ |
    ⟨q, σq, hsq, kk, hkk, hq, hf⟩
  · match kk, hkk with
    | 6, _ | 7, _ | 8, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
  · match kk, hkk with
    | 2, _ =>
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      have e := hsts.conc_eq hq (s1a_unique hes hl hos hsts hq) 2 (by simp [S_1a]) (by simp [S_1a])
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at e
      rw [hmp.2.2, hms.2.2, (tag_eq e.2).2, ← (tag_eq hf.2).2]
    | 0, _ | 1, _ => simp [S_1a] at hf
    | 3, _ | 4, _ | 5, _ =>
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match kk, hkk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      rw [hbS, (bb_agents hes hq).1] at hf
      exact absurd (pub_eq_pub.1 hf.1) (by decide)

/-- The ballot in the voter's state `AgSt_H3` is that of an `H_2` step. -/
theorem h3_h2 (hes : ReachableE rules es) {t : Nat} {X d p bb v b c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H3 X ⟪d, p, bb, v, b, c⟫)))) :
    ∃ (p2 : List (Entry Fact Action)) (σ2 : H_2.Vars) (hs2 : List Nat), StepAt rules es p2 H_2 σ2 hs2 ∧ b = σ2.b := by
  obtain ⟨q3, σ3, hs3, k3, hk3, hq3, hf3⟩ := only_rule_fact hes H_3 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
  simp only [H_3, List.length_cons, List.length_nil] at hk3
  match k3, hk3 with
  | 0, _ =>
    simp only [H_3, List.getElem_cons_zero, Fact.AgSt_H3.injEq] at hf3
    have e3 := tuple_inj' (by simp) hf3.2
    simp only [List.cons.injEq, and_true] at e3
    obtain ⟨t2, -, ht2⟩ := prem_get hq3 0 (by simp [H_3])
    simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht2
    obtain ⟨q2, σ2, hs2, k2, hk2, hq2, hf2⟩ := only_rule_fact hes H_2 ht2 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm)
    simp only [H_2, List.length_cons, List.length_nil] at hk2
    match k2, hk2 with
    | 0, _ =>
      simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf2
      have e2 := tuple_inj' (by simp) hf2.2
      simp only [List.cons.injEq, and_true] at e2
      exact ⟨q2, σ2, hs2, hq2, e3.2.2.2.2.1.trans e2.2.2.2.2⟩
    | 1, _ => simp [H_2] at hf2

end VoterCore

theorem VoterC_proof : VoterC := by
  rintro tr h hlin ⟨hHP, hPS, -, -, hos, -⟩ H b j b1 hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  refine .inl ?_
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hm; done)
  simp only [H_4, List.mem_cons, List.not_mem_nil, or_false, Action.Verify.injEq, reduceCtorEq, false_or] at hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_4])
  simp only [H_4, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨p2, σ2, hs2, hst2, hb2⟩ := h3_h2 hes ht0
  have hBB := h3_bb hes ht0
  -- the board the voter read from: a `BB` step
  obtain ⟨t, -, ht⟩ := prem_get hst 1 (by simp [H_4])
  simp only [H_4, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  rcases outA_origin hes ht' with ⟨q, σq, hsq, kk, hkk, hq, hf⟩ | ⟨q, σq, hsq, kk, hkk, hq, hf⟩ |
    ⟨q, σq, hsq, kk, hkk, hq, hf⟩
  · match kk, hkk with
    | 6, _ | 7, _ | 8, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 9, _ => simp [Setup] at hf
  · match kk, hkk with
    | 0, _ | 1, _ => simp [S_1a] at hf
    | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [S_1a, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      rw [hBB, s1a_agent hes hq] at hf
      exact absurd (pub_eq_pub.1 hf.1) (by decide)
  · refine ⟨σq.BB, q.length + BB.nFresh, ?_⟩
    rw [hm.2.1, hb2, ← ballot_posted hes hl hos hHP hPS hst2 hq]
    exact act_of_step hq (by simp [BB])

end mixvote_ShHh
