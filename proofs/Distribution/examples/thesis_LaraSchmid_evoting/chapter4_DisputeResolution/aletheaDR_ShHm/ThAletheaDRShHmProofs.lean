/-
  Design document §16 (D70): the `onlyonce` lemmas of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHm.spthy`, without hypotheses. Each is proven
  from the origin lemmas and `Linear`: the rule that logs the action consumes a linear state fact that
  one rule stores once (`Setup`, by the restriction `OneSetup`, or a rule whose action is already
  unique). The proofs were written by `scripts/onlyonce.py` and are checked by Lean.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace aletheaDR_ShHm

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- **`onlyonce5`**: `P` consumes the linear `AgSt_P0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce5_proof : onlyonce5 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_P0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 2 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.P1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 2) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [P] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [P]))).2
      simp only [P, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, P, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 2) ra rb hra hrb hla hlb).1

/-- **`onlyonce6`**: `P_2` consumes the linear `AgSt_P1`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce6_proof : onlyonce6 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_P1 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 3 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.P2) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 3) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [P_2] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [P_2]))).2
      simp only [P_2, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, P_2, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 3) ra rb hra hrb hla hlb).1

/-- **`onlyonce7`**: `D_1` consumes the linear `AgSt_D0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce7_proof : onlyonce7 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_D0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 0 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.D1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 0) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [D_1] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [D_1]))).2
      simp only [D_1, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, D_1, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 0) ra rb hra hrb hla hlb).1

/-- **`onlyonce8`**: `S_1a` consumes the linear `AgSt_S0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce8_proof : onlyonce8 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_S0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 8 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.S1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 8) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [S_1a] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [S_1a]))).2
      simp only [S_1a, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, S_1a, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 8) ra rb hra hrb hla hlb).1

/-- **`onlyonce9`**: `BB` consumes the linear `AgSt_BB0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce9_proof : onlyonce9 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_BB0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 4 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
    | 5, _ => simp at hf
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.End) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 4) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hact; done)
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [BB] using this
    match hs, hln with
    | [h0, h1, h2, h3, h4], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [BB]))).2
      simp only [BB, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, BB, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 4) ra rb hra hrb hla hlb).1

/-- **`onlyonce10`**: `A_1` consumes the linear `AgSt_A0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce10_proof : onlyonce10 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_A0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 1 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.A1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 1) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, D_1, P, S_1a, P_2, BB, A_1] at hact; done)
    have hln : hs.length = 6 := by have := hstep.checks.1; simpa [A_1] using this
    match hs, hln with
    | [h0, h1, h2, h3, h4, h5], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [A_1]))).2
      simp only [A_1, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, A_1, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 1) ra rb hra hrb hla hlb).1

end aletheaDR_ShHm
