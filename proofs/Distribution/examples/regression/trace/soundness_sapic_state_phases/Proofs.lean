/-
  Design document §14 item 31, §16 (D70): `branch_value`, `parallel_value` and `stopped_value` of
  `examples/regression/trace/soundness-sapic-state-phases.spthy`, on Tamarin's translation of the
  processes `Branch | Parallel | StopLocked`, without hypotheses.

  Tamarin translates each process's cell `s` with its optimisation: the linear fact
  `L_PureState(s, v)` holds its value, an insert stores a new one, and a lookup consumes it. The
  three processes create their cells with `new s` in three rules, so the cells are different fresh
  values (`fresh_ne'`): a lookup of one cell never reads an insert into another.
  - `stopped_value`: `StopLocked` inserts only `'value'`.
  - `parallel_value`: by induction along the trace, every value of `Parallel`'s cell is `'value'`
    (`par_value`): `insert s,'value'`, or a write-back `insert s,v` of a value `v` that a lookup
    consumed earlier.
  - `branch_value`: `Branch` inserts `'left'` in one branch of its `if` and `'right'` in the
    other. Under `single_session` the process runs once (`Once`), and the two branches consume the
    same state fact of the one `in(choice)` step, so only one of them runs.
-/
import Distribution.examples.regression.trace.soundness_sapic_state_phases.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicStatePhases

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, p_0_1, Branch_0_11, news_0_111, newStateChannelchannel_0_1111, inchoice_0_11111, ifchoiceleft_0_111111, ifchoiceleft_1_111111, insertsleft_0_1111111, locks_0_11111111, lookupsasv_0_111111111, eventBranchleftv_0_1111111111, p_0_11111111111, insertsright_0_1111112, locks_0_11111121, lookupsasv_0_111111211, eventBranchrightv_0_1111112111, p_0_11111121111, Parallel_0_12, news_0_121, newStateChannelchannel_0_1211, insertsvalue_0_12111, p_0_121111, locks_0_1211111, lookupsasv_0_12111111, eventParallelleftv_0_121111111, insertsv_0_1211111111, unlocks_0_12111111111, p_0_121111111111, locks_0_1211112, lookupsasv_0_12111121, eventParallelrightv_0_121111211, insertsv_0_1211112111, unlocks_0_12111121111, p_0_121111211111, StopLocked_0_2, news_0_21, newStateChannelchannel_0_211, insertsvalue_0_2111, locks_0_21111, lookupsasv_0_211111, eventStoppedv_0_2111111, p_0_21111111] at $hm:ident; done)))

set_option hygiene false in
/-- `sapic_back h => p σ hs h' hE hlt`: the step `h'` that stored the state fact that step `h`
    consumed (premise 0), the equalities `hE` of its terms with `h`'s, and its earlier event `hlt`. -/
local macro "sapic_back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, _hu, _hstu, -⟩ := prem0_linear $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_ hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_ hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111112 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111121 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111112111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111121111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_12 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_12 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_121 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_121 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_12111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_12111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_121111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_121111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1211111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1211111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_12111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_12111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_121111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_121111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1211111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1211111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_12111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_12111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_121111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_121111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1211112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1211112 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_12111121 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_12111121 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_121111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_121111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1211112111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1211112111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_12111121111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_12111121111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_121111211111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_121111211111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_2 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_21 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_2111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_21111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_211111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_2111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_21111111 hes _hstu; have $hE : True := trivial)
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))

section Cells

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-! ### The cells of the three processes -/

theorem cellB_left {p : List (Entry Fact Action)} {σ : insertsleft_0_1111111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsleft_0_1111111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_111 σN hsN ∧
      news_0_111.«s.1» (freshVec pN.length news_0_111.nFresh) = σ.«s.1» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  sapic_back h3 => p4 σ4 hs4 h4 e4 l4
  exact ⟨p4, σ4, hs4, h4, by simp only [e4, e3, e2, e1]⟩

theorem cellB_right {p : List (Entry Fact Action)} {σ : insertsright_0_1111112.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsright_0_1111112 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_111 σN hsN ∧
      news_0_111.«s.1» (freshVec pN.length news_0_111.nFresh) = σ.«s.1» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  sapic_back h3 => p4 σ4 hs4 h4 e4 l4
  exact ⟨p4, σ4, hs4, h4, by simp only [e4, e3, e2, e1]⟩

theorem cellB_lookL {p : List (Entry Fact Action)} {σ : lookupsasv_0_111111111.Vars} {hs : List Nat}
    (h : StepAt rules es p lookupsasv_0_111111111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_111 σN hsN ∧
      news_0_111.«s.1» (freshVec pN.length news_0_111.nFresh) = σ.«s.1» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellB_left hes h2
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e2, e1]⟩

theorem cellB_lookR {p : List (Entry Fact Action)} {σ : lookupsasv_0_111111211.Vars} {hs : List Nat}
    (h : StepAt rules es p lookupsasv_0_111111211 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_111 σN hsN ∧
      news_0_111.«s.1» (freshVec pN.length news_0_111.nFresh) = σ.«s.1» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellB_right hes h2
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e2, e1]⟩

theorem cellP_ins {p : List (Entry Fact Action)} {σ : insertsvalue_0_12111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsvalue_0_12111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_121 σN hsN ∧
      news_0_121.«s.2» (freshVec pN.length news_0_121.nFresh) = σ.«s.2» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  exact ⟨p2, σ2, hs2, h2, by simp only [e2, e1]⟩

theorem cellP_lookL {p : List (Entry Fact Action)} {σ : lookupsasv_0_12111111.Vars} {hs : List Nat}
    (h : StepAt rules es p lookupsasv_0_12111111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_121 σN hsN ∧
      news_0_121.«s.2» (freshVec pN.length news_0_121.nFresh) = σ.«s.2» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellP_ins hes h3
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e3, e2, e1]⟩

theorem cellP_lookR {p : List (Entry Fact Action)} {σ : lookupsasv_0_12111121.Vars} {hs : List Nat}
    (h : StepAt rules es p lookupsasv_0_12111121 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_121 σN hsN ∧
      news_0_121.«s.2» (freshVec pN.length news_0_121.nFresh) = σ.«s.2» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellP_ins hes h3
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e3, e2, e1]⟩

theorem cellP_wbL {p : List (Entry Fact Action)} {σ : insertsv_0_1211111111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsv_0_1211111111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_121 σN hsN ∧
      news_0_121.«s.2» (freshVec pN.length news_0_121.nFresh) = σ.«s.2» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellP_lookL hes h2
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e2, e1]⟩

theorem cellP_wbR {p : List (Entry Fact Action)} {σ : insertsv_0_1211112111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsv_0_1211112111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_121 σN hsN ∧
      news_0_121.«s.2» (freshVec pN.length news_0_121.nFresh) = σ.«s.2» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellP_lookR hes h2
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e2, e1]⟩

theorem cellS_ins {p : List (Entry Fact Action)} {σ : insertsvalue_0_2111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsvalue_0_2111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_21 σN hsN ∧
      news_0_21.«s.3» (freshVec pN.length news_0_21.nFresh) = σ.«s.3» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  exact ⟨p2, σ2, hs2, h2, by simp only [e2, e1]⟩

theorem cellS_look {p : List (Entry Fact Action)} {σ : lookupsasv_0_211111.Vars} {hs : List Nat}
    (h : StepAt rules es p lookupsasv_0_211111 σ hs) :
    ∃ pN σN hsN, StepAt rules es pN news_0_21 σN hsN ∧
      news_0_21.«s.3» (freshVec pN.length news_0_21.nFresh) = σ.«s.3» := by
  sapic_back h => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellS_ins hes h2
  exact ⟨pN, σN, hsN, hN, by rw [eN]; simp only [e2, e1]⟩

end Cells

/-- The cells of the three processes differ. -/
theorem ne_BP {es : List (Entry Fact Action)} {p p' : List (Entry Fact Action)} {σ σ' : _} {hs hs' : List Nat}
    (h : StepAt rules es p news_0_111 σ hs) (h' : StepAt rules es p' news_0_121 σ' hs') :
    news_0_111.«s.1» (freshVec p.length news_0_111.nFresh) ≠ news_0_121.«s.2» (freshVec p'.length news_0_121.nFresh) :=
  fresh_ne' rule_names_nodup h h' (by decide) (by decide) (by decide)

theorem ne_BS {es : List (Entry Fact Action)} {p p' : List (Entry Fact Action)} {σ σ' : _} {hs hs' : List Nat}
    (h : StepAt rules es p news_0_111 σ hs) (h' : StepAt rules es p' news_0_21 σ' hs') :
    news_0_111.«s.1» (freshVec p.length news_0_111.nFresh) ≠ news_0_21.«s.3» (freshVec p'.length news_0_21.nFresh) :=
  fresh_ne' rule_names_nodup h h' (by decide) (by decide) (by decide)

theorem ne_PS {es : List (Entry Fact Action)} {p p' : List (Entry Fact Action)} {σ σ' : _} {hs hs' : List Nat}
    (h : StepAt rules es p news_0_121 σ hs) (h' : StepAt rules es p' news_0_21 σ' hs') :
    news_0_121.«s.2» (freshVec p.length news_0_121.nFresh) ≠ news_0_21.«s.3» (freshVec p'.length news_0_21.nFresh) :=
  fresh_ne' rule_names_nodup h h' (by decide) (by decide) (by decide)

/-- **Every value of `Parallel`'s cell is `'value'`**, by induction along the trace. -/
theorem par_value {es : List (Entry Fact Action)} (hes : ReachableE rules es) :
    ∀ u : Nat, ∀ {x y : Bytes}, es[u]? = some (Entry.st (.user (Fact.L_PureState x y))) →
      ∀ {pN : List (Entry Fact Action)} {σN : news_0_121.Vars} {hsN : List Nat},
      StepAt rules es pN news_0_121 σN hsN → news_0_121.«s.2» (freshVec pN.length news_0_121.nFresh) = x →
      y = pub "value" := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro x y hu pN σN hsN hN hx
  rcases origin_L_PureState hes hu with ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ |
    ⟨p1, σ1, hs1, h1, rfl, -, ey⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, ey⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, ey⟩ |
    ⟨p1, σ1, hs1, h1, rfl, ex, -⟩
  · obtain ⟨pB, σB, hsB, hB, eB⟩ := cellB_left hes h1
    exact absurd (eB.trans (ex.trans hx.symm)) (ne_BP hB hN)
  · obtain ⟨pB, σB, hsB, hB, eB⟩ := cellB_right hes h1
    exact absurd (eB.trans (ex.trans hx.symm)) (ne_BP hB hN)
  · exact ey.symm
  · -- the left write-back of a value that the left lookup consumed
    sapic_back h1 => p2 σ2 hs2 h2 e2 l2
    sapic_back h2 => p3 σ3 hs3 h3 e3 l3
    obtain ⟨u', hu', hstu', -⟩ := prem1_linear h3 rfl
    have := ih u' (by omega) hstu' hN (by simp only [e3, e2, ex]; exact hx)
    rw [← ey]; simp only [e3, e2] at this; exact this
  · -- the right write-back of a value that the right lookup consumed
    sapic_back h1 => p2 σ2 hs2 h2 e2 l2
    sapic_back h2 => p3 σ3 hs3 h3 e3 l3
    obtain ⟨u', hu', hstu', -⟩ := prem1_linear h3 rfl
    have := ih u' (by omega) hstu' hN (by simp only [e3, e2, ex]; exact hx)
    rw [← ey]; simp only [e3, e2] at this; exact this
  · obtain ⟨pS, σS, hsS, hS, eS⟩ := cellS_ins hes h1
    exact absurd (hx.trans (ex.symm.trans eS.symm)) (ne_PS hN hS)

theorem parallel_value_proof : parallel_value := by
  intro tr h _ _ label v i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  · simp only [eventParallelleftv_0_121111111, List.mem_singleton, Action.Parallel.injEq] at hm
    sapic_back hst => pL σL hsL hL eL lt
    obtain ⟨u, hu, hstu, -⟩ := prem1_linear hL rfl
    obtain ⟨pN, σN, hsN, hN, eN⟩ := cellP_lookL hes hL
    have := par_value hes u hstu hN eN
    rw [hm.2]; simp only [eL] at this; exact this
  · simp only [eventParallelrightv_0_121111211, List.mem_singleton, Action.Parallel.injEq] at hm
    sapic_back hst => pL σL hsL hL eL lt
    obtain ⟨u, hu, hstu, -⟩ := prem1_linear hL rfl
    obtain ⟨pN, σN, hsN, hN, eN⟩ := cellP_lookR hes hL
    have := par_value hes u hstu hN eN
    rw [hm.2]; simp only [eL] at this; exact this

theorem stopped_value_proof : stopped_value := by
  intro tr h _ _ v i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventStoppedv_0_2111111, List.mem_singleton, Action.Stopped.injEq] at hm
  subst hm
  sapic_back hst => pL σL hsL hL eL lt
  obtain ⟨u, hu, hstu, -⟩ := prem1_linear hL rfl
  obtain ⟨pN, σN, hsN, hN, eN⟩ := cellS_look hes hL
  rcases origin_L_PureState hes hstu with ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ |
    ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ |
    ⟨p1, σ1, hs1, h1, rfl, -, ey⟩
  · obtain ⟨pB, σB, hsB, hB, eB⟩ := cellB_left hes h1
    exact absurd (eB.trans (ex.trans eN.symm)) (ne_BS hB hN)
  · obtain ⟨pB, σB, hsB, hB, eB⟩ := cellB_right hes h1
    exact absurd (eB.trans (ex.trans eN.symm)) (ne_BS hB hN)
  · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_ins hes h1
    exact absurd (eP.trans (ex.trans eN.symm)) (ne_PS hP hN)
  · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_wbL hes h1
    exact absurd (eP.trans (ex.trans eN.symm)) (ne_PS hP hN)
  · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_wbR hes h1
    exact absurd (eP.trans (ex.trans eN.symm)) (ne_PS hP hN)
  · rw [← eL.2.2.2, ← ey]

/-- The step `in(choice)` of `Branch` happens once. -/
theorem once_choice {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) : Once rules es inchoice_0_11111 := by
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es p_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es p_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es Branch_0_11 := sapic_once hl hes o2 origin_State_11
  have o4 : Once rules es news_0_111 := sapic_once hl hes o3 origin_State_111
  have o5 : Once rules es newStateChannelchannel_0_1111 := sapic_once hl hes o4 origin_State_1111
  have o6 : Once rules es inchoice_0_11111 := sapic_once hl hes o5 origin_State_11111
  exact @o6

/-- **Only one branch of `Branch`'s `if` runs**: both consume the state fact of the one
    `in(choice)` step. -/
theorem one_branch {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (o : Once rules es inchoice_0_11111) {p p' : List (Entry Fact Action)} {σ : ifchoiceleft_0_111111.Vars}
    {σ' : ifchoiceleft_1_111111.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p ifchoiceleft_0_111111 σ hs) (h' : StepAt rules es p' ifchoiceleft_1_111111 σ' hs') :
    False := by
  obtain ⟨u, -, hu, hlu⟩ := prem0_linear h rfl
  obtain ⟨u', -, hu', hlu'⟩ := prem0_linear h' rfl
  obtain ⟨pC, σC, hsC, hC, rfl, -⟩ := origin_State_111111 hes hu
  obtain ⟨pC', σC', hsC', hC', rfl, -⟩ := origin_State_111111 hes hu'
  rw [o hC hC'] at hlu
  obtain ⟨hr, -⟩ := same_event rule_names_nodup h h' (consumed_once hl h h' hlu hlu')
  exact absurd (congrArg Rule.name hr) (by simp [ifchoiceleft_0_111111, ifchoiceleft_1_111111])

theorem branch_value_proof : branch_value := by
  intro tr h hlin hr label v i hi
  obtain ⟨-, -, hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  have o : Once rules es inchoice_0_11111 := once_choice hes hl hss
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  · -- the `then` branch
    simp only [eventBranchleftv_0_1111111111, List.mem_singleton, Action.Branch.injEq] at hm
    rw [hm.1, hm.2]
    sapic_back hst => pL σL hsL hL eL lt
    obtain ⟨u, hu, hstu, -⟩ := prem1_linear hL rfl
    obtain ⟨pN, σN, hsN, hN, eN⟩ := cellB_lookL hes hL
    sapic_back hL => pK σK hsK hK eK lt1
    sapic_back hK => pI σI hsI hI eI lt2
    sapic_back hI => pF σF hsF hF eF lt3
    rcases origin_L_PureState hes hstu with ⟨p1, σ1, hs1, h1, rfl, -, ey⟩ | ⟨p1, σ1, hs1, h1, rfl, -, -⟩ |
      ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ |
      ⟨p1, σ1, hs1, h1, rfl, ex, -⟩
    · rw [← eL.2.2.2.2, ← ey]
    · sapic_back h1 => pF' σF' hsF' hF' eF' lt4
      exact (one_branch hes hl o hF hF').elim
    · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_ins hes h1
      exact absurd (eN.trans (ex.symm.trans eP.symm)) (ne_BP hN hP)
    · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_wbL hes h1
      exact absurd (eN.trans (ex.symm.trans eP.symm)) (ne_BP hN hP)
    · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_wbR hes h1
      exact absurd (eN.trans (ex.symm.trans eP.symm)) (ne_BP hN hP)
    · obtain ⟨pS, σS, hsS, hS, eS⟩ := cellS_ins hes h1
      exact absurd (eN.trans (ex.symm.trans eS.symm)) (ne_BS hN hS)
  · -- the `else` branch
    simp only [eventBranchrightv_0_1111112111, List.mem_singleton, Action.Branch.injEq] at hm
    rw [hm.1, hm.2]
    sapic_back hst => pL σL hsL hL eL lt
    obtain ⟨u, hu, hstu, -⟩ := prem1_linear hL rfl
    obtain ⟨pN, σN, hsN, hN, eN⟩ := cellB_lookR hes hL
    sapic_back hL => pK σK hsK hK eK lt1
    sapic_back hK => pI σI hsI hI eI lt2
    sapic_back hI => pF σF hsF hF eF lt3
    rcases origin_L_PureState hes hstu with ⟨p1, σ1, hs1, h1, rfl, -, -⟩ | ⟨p1, σ1, hs1, h1, rfl, -, ey⟩ |
      ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ | ⟨p1, σ1, hs1, h1, rfl, ex, -⟩ |
      ⟨p1, σ1, hs1, h1, rfl, ex, -⟩
    · sapic_back h1 => pF' σF' hsF' hF' eF' lt4
      exact (one_branch hes hl o hF' hF).elim
    · rw [← eL.2.2.2.2, ← ey]
    · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_ins hes h1
      exact absurd (eN.trans (ex.symm.trans eP.symm)) (ne_BP hN hP)
    · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_wbL hes h1
      exact absurd (eN.trans (ex.symm.trans eP.symm)) (ne_BP hN hP)
    · obtain ⟨pP, σP, hsP, hP, eP⟩ := cellP_wbR hes h1
      exact absurd (eN.trans (ex.symm.trans eP.symm)) (ne_BP hN hP)
    · obtain ⟨pS, σS, hsS, hS, eS⟩ := cellS_ins hes h1
      exact absurd (eN.trans (ex.symm.trans eS.symm)) (ne_BS hN hS)

end SoundnessSapicStatePhases
