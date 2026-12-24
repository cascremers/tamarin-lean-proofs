/-
  Design document §16 (D70): `Tall_As_Rec_D` of
  `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy`, without
  hypotheses.

  The auditor `A_1` reads the bulletin board `'BB'` over the authentic channel: the ballot and the vote
  from the single `BB` step (`OneSetup`, `Linear`), whose actions `BB_rec` and `BB_tal` record them,
  and `spkD` from `Setup`, which logs `BB_pskDs`; the server posts under its own name `'S'`. Its
  patterns and `VerifyA2` give the witnesses.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_vot_HE_ShHh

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
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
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
    rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm'; done)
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
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 9),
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
    (∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 9),
      StepAt rules es pre Setup σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : S_1a.Vars) (hs : List Nat) (k : Nat) (hk : k < 5),
      StepAt rules es pre S_1a σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (S_1a.concs σ (freshVec pre.length S_1a.nFresh))[k]'(by simp [S_1a]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : BB.Vars) (hs : List Nat) (k : Nat) (hk : k < 4),
      StepAt rules es pre BB σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (BB.concs σ (freshVec pre.length BB.nFresh))[k]'(by simp [BB]; omega)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
  · exact .inl ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf.symm⟩
  · exact .inr (.inl ⟨pre, σ, hs, c, by simpa [S_1a] using hc, hstep, hf.symm⟩)
  · exact .inr (.inr ⟨pre, σ, hs, c, by simpa [BB] using hc, hstep, hf.symm⟩)

/-- The server and the `BB` step are `'S'` and `'BB'`, the auditor's board `'BB'`. -/
theorem s1a_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_1a.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_1a σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_1a])
  simp only [S_1a, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm)
  match k, hk with
  | 5, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S0.injEq] at hf
    exact hf.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf

theorem a1_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_1 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_1])
  simp only [A_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm)
  match k, hk with
  | 2, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_A0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf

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
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, σ.spkDa⟫))) ∧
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
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := setup_fact hes ht' (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  have hk5 : k = 3 := by
    match k, hk with
    | 3, _ => rfl
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf
  have hk5' : k' = 3 := by
    match k', hk' with
    | 3, _ => rfl
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf'
  subst hk5 hk5'
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [BB] at this
  omega

end

theorem Tall_As_Rec_D_proof : Tall_As_Rec_D := by
  rintro tr h hlin ⟨hos, -⟩ A a spkD p votes ballots bPrimes sk xa ra ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h6
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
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
      | 4, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
      | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf
    · match k, hk with
      | 0, _ => simp [S_1a] at hf
      | 1, _ | 2, _ | 3, _ | 4, _ =>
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
      | 4, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        exact absurd (tag_eq hf.2).1 (by decide)
      | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf
    · match k, hk with
      | 0, _ => simp [S_1a] at hf
      | 1, _ | 2, _ | 3, _ | 4, _ =>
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
      | 4, _ =>
        simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
        obtain ⟨hX, hu⟩ := hf
        rw [hX, hu]
        exact ⟨_, act_of_step hq (by simp [Setup])⟩
      | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [Setup] at hf
    · match k, hk with
      | 0, _ => simp [S_1a] at hf
      | 1, _ | 2, _ | 3, _ | 4, _ =>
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

end aletheaD_vot_HE_ShHh
