/-
  Design document §16 (D70): the `onlyonce` lemmas of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy`, without hypotheses. Each is proven
  from the origin lemmas and `Linear`: the rule that logs the action consumes a linear state fact that
  one rule stores once (`Setup`, by the restriction `OneSetup`, or a rule whose action is already
  unique). The proofs were written by `scripts/onlyonce.py` and are checked by Lean.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace aletheaD_vot_HE_ShHh

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- **`onlyonce1`**: `H_1` consumes the linear `AgSt_H0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce1_proof : onlyonce1 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_H0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 0 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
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
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.H1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 0) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [H_1] using this
    match hs, hln with
    | [h0], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [H_1]))).2
      simp only [H_1, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, H_1, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 0) ra rb hra hrb hla hlb).1

/-- **`onlyonce2`**: `H_2` consumes the linear `AgSt_H1`, which only `H_1` stores (once, by `onlyonce1`). -/
theorem onlyonce2_proof : onlyonce2 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  have hu := onlyonce1_proof tr h hlin hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_H1 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.H1) ∧ x = e + 1 + 0 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
    simp only [H_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, H_1]⟩, rfl⟩
    | 1, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.H2) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 0) ∧
        ActionAt (build es) e (LAction.user Action.H1) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [H_2] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [H_2]))).2
      simp only [H_2, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, H_2, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hu ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 0) ra rb hra hrb hla hlb).1

/-- **`onlyonce3`**: `H_3` consumes the linear `AgSt_H2`, which only `H_2` stores (once, by `onlyonce2`). -/
theorem onlyonce3_proof : onlyonce3 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  have hu := onlyonce2_proof tr h hlin hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_H2 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.H2) ∧ x = e + 1 + 0 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
    simp only [H_2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, H_2]⟩, rfl⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.H3) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 0) ∧
        ActionAt (build es) e (LAction.user Action.H2) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [H_3] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [H_3]))).2
      simp only [H_3, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, H_3, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hu ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 0) ra rb hra hrb hla hlb).1

/-- **`onlyonce4`**: `D_1` consumes the linear `AgSt_D0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce4_proof : onlyonce4 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_D0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 1 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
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
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.D1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 1) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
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
  obtain rfl := hres.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 1) ra rb hra hrb hla hlb).1

/-- **`onlyonce5`**: `S_1a` consumes the linear `AgSt_S0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce5_proof : onlyonce5 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_S0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 5 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ =>
      have hev := hstep.event
      exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩, rfl⟩
    | 6, _ => simp at hf
    | 7, _ => simp at hf
    | 8, _ => simp at hf
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.S1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 5) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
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
  obtain rfl := hres.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 5) ra rb hra hrb hla hlb).1

/-- **`onlyonce6`**: `BB` consumes the linear `AgSt_BB0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce6_proof : onlyonce6 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_BB0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 3 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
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
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.BB) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 3) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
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
  obtain rfl := hres.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 3) ra rb hra hrb hla hlb).1

/-- **`onlyonce7`**: `A_1` consumes the linear `AgSt_A0`, which only `Setup` stores, once by `OneSetup`. -/
theorem onlyonce7_proof : onlyonce7 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x a0 a1, es[x]? = some (.st (.user (Fact.AgSt_A0 a0 a1))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 + 2 := by
    intro x a0 a1 hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hm; done)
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
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.A1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1 + 2) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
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
  obtain rfl := hres.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1 + 2) ra rb hra hrb hla hlb).1

end aletheaD_vot_HE_ShHh
