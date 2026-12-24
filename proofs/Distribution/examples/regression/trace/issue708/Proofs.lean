/-
  Design document §14 item 31, §16 (D70): `AlwaysOldOrNew` and `OldThenNew` of
  `examples/regression/trace/issue708.spthy` (theory `test_state`), on Tamarin's translation of the
  process `new state; in(~x); insert state,'oldstate'; !(lock state; lookup state as x in
  event Read(state, x); insert state,'newstate'; unlock state)`, without hypotheses.

  - `AlwaysOldOrNew`: a `Read(s, x)` follows the lookup, which logs `IsIn(s, x)`; by `set_in`,
    `Insert(s, x)` was logged, and the only inserts are of `'oldstate'` and `'newstate'`.
  - `OldThenNew`: reader `j` reads `'oldstate'` and reader `i` reads `'newstate'`, which a reader
    `k` inserted (`set_in`) before `i`'s lookup. The readers' critical sections do not overlap
    (`locking_0`), and a reader's lock is a fresh value, which identifies its steps (the origin
    kit's `R.unique_lock`). If `j` locked before `k`, `j` unlocked before `k` locked, so `j`'s
    read is before `k`'s insert. If `k` locked before `j`, `k`'s insert of `'newstate'` is
    before `j`'s lookup and after the insert of `'oldstate'` (the process runs once under
    `single_session`, and every reader starts after that insert), so `set_in` would not let `j`
    read `'oldstate'`. If both locks are one step, `j` is `k`.
-/
import Distribution.examples.regression.trace.issue708.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace test_state

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, newstate_0_, inx_0_1, insertstateoldstate_0_11, p_0_111, p_1_111, readerstate_0_1111, lockstate_0_11111, lookupstateasx_0_111111, lookupstateasx_1_111111, eventReadstatex_0_1111111, insertstatenewstate_0_11111111, unlockstate_0_111111111, p_0_1111111111, p_0_1111112] at $hm:ident; done)))

set_option hygiene false in
/-- `sapic_back h => p σ hs h' hE hlt`: the step `h'` that stored the state fact that step `h`
    consumed (premise 0), the equalities `hE` of its terms with `h`'s, and its earlier event `hlt`. -/
local macro "sapic_back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, _hu, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_1111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_1111 hes _hstu; have $hE : True := trivial)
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
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111112 hes _hstu; have $hE : True := trivial)
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))

theorem AlwaysOldOrNew_proof : AlwaysOldOrNew := by
  intro tr h _ hr s x i hi
  obtain ⟨hin, -, -, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventReadstatex_0_1111111, List.mem_singleton, Action.Read.injEq] at hm
  sapic_back hst => pL σL hsL hL eL lt
  obtain ⟨t2, ⟨hins, -⟩, -⟩ := hin _ _ _ (act_of_step trace_disjoint hL
    (a := Action.IsIn σL.«state.1» σL.«x.2») (by simp [lookupstateasx_0_111111]))
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of trace_disjoint hes hins
  sapic_cases hst2 hm2
  · simp only [insertstateoldstate_0_11, List.mem_singleton, Action.Insert.injEq] at hm2
    left; rw [hm.2, ← eL.2.2.2, hm2.2]
  · simp only [insertstatenewstate_0_11111111, List.mem_singleton, Action.Insert.injEq] at hm2
    right; rw [hm.2, ← eL.2.2.2, hm2.2]

/-- Every reader's lock comes after the insert of `'oldstate'` (the one step of
    `insertstateoldstate_0_11`, as the process runs once). -/
theorem lock_after_old {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) {p0 pK : List (Entry Fact Action)} {σ0 : insertstateoldstate_0_11.Vars}
    {σK : lockstate_0_11111.Vars} {hs0 hsK : List Nat}
    (h0 : StepAt rules es p0 insertstateoldstate_0_11 σ0 hs0) (hK : StepAt rules es pK lockstate_0_11111 σK hsK) :
    p0.length + insertstateoldstate_0_11.nFresh < pK.length + lockstate_0_11111.nFresh := by
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es newstate_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es inx_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es insertstateoldstate_0_11 := sapic_once hl hes o2 origin_State_11
  sapic_back hK => p1 σ1 hs1 h1 e1 l1
  sapic_back h1 => p2 σ2 hs2 h2 e2 l2
  sapic_back h2 => p3 σ3 hs3 h3 e3 l3
  sapic_back h3 => p4 σ4 hs4 h4 e4 l4
  have := o3 h0 h4
  omega

theorem OldThenNew_proof : OldThenNew := by
  intro tr h hlin hr s i j ⟨hi, hj⟩
  obtain ⟨hin, -, hss, hlock, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- reader `j` reads `'oldstate'`
  obtain ⟨pj, rj, σj, hsj, hRj, rfl, hmj⟩ := step_of trace_disjoint hes hj
  sapic_cases hRj hmj
  simp only [eventReadstatex_0_1111111, List.mem_singleton, Action.Read.injEq] at hmj
  sapic_back hRj => pLj σLj hsLj hLj eLj ltj1
  sapic_back hLj => pKj σKj hsKj hKj eKj ltj2
  -- reader `i` reads `'newstate'`, which reader `k` inserted before `i`'s lookup
  obtain ⟨pi, ri, σi, hsi, hRi, rfl, hmi⟩ := step_of trace_disjoint hes hi
  sapic_cases hRi hmi
  simp only [eventReadstatex_0_1111111, List.mem_singleton, Action.Read.injEq] at hmi
  sapic_back hRi => pLi σLi hsLi hLi eLi lti1
  obtain ⟨t2', ⟨hins', hlt'⟩, -⟩ := hin _ _ _ (act_of_step trace_disjoint hLi
    (a := Action.IsIn σLi.«state.1» σLi.«x.2») (by simp [lookupstateasx_0_111111]))
  obtain ⟨pk, rk, σk, hsk, hIk, rfl, hmk⟩ := step_of trace_disjoint hes hins'
  sapic_cases hIk hmk
  · -- not the insert of `'oldstate'`
    simp only [insertstateoldstate_0_11, List.mem_singleton, Action.Insert.injEq] at hmk
    have : pub "newstate" = pub "oldstate" := by rw [hmi.2, ← eLi.2.2.2, hmk.2]
    exact absurd (pub_inj this) (by decide)
  simp only [insertstatenewstate_0_11111111, List.mem_singleton, Action.Insert.injEq] at hmk
  sapic_back hIk => pRk σRk hsRk hRk eRk ltk1
  sapic_back hRk => pLk σLk hsLk hLk eLk ltk2
  sapic_back hLk => pKk σKk hsKk hKk eKk ltk3
  -- the cell of both readers is `s`
  have sj : σKj.«state.1» = s := by simp only [eKj, eLj]; exact hmj.1.symm
  have sk : σKk.«state.1» = s := by simp only [eKk, eLk, eRk]; rw [← hmk.1]; simp only [eLi]; exact hmi.1.symm
  -- their locks
  have aLj := act_of_step trace_disjoint hKj
    (a := Action.Lock_0 (pub "0") (lockstate_0_11111.lock (freshVec pKj.length lockstate_0_11111.nFresh)) σKj.«state.1»)
    (by simp [lockstate_0_11111])
  have aLj' := act_of_step trace_disjoint hKj
    (a := Action.Lock (pub "0") (lockstate_0_11111.lock (freshVec pKj.length lockstate_0_11111.nFresh)) σKj.«state.1»)
    (by simp [lockstate_0_11111])
  have aLk := act_of_step trace_disjoint hKk
    (a := Action.Lock_0 (pub "0") (lockstate_0_11111.lock (freshVec pKk.length lockstate_0_11111.nFresh)) σKk.«state.1»)
    (by simp [lockstate_0_11111])
  have aLk' := act_of_step trace_disjoint hKk
    (a := Action.Lock (pub "0") (lockstate_0_11111.lock (freshVec pKk.length lockstate_0_11111.nFresh)) σKk.«state.1»)
    (by simp [lockstate_0_11111])
  rw [sj] at aLj aLj'
  rw [sk] at aLk aLk'
  -- the locks of the readers' chains
  have lj : lockstate_0_11111.lock (freshVec pKj.length lockstate_0_11111.nFresh) = σj.lock := by
    simp only [eKj, eLj]
  have lk : lockstate_0_11111.lock (freshVec pKk.length lockstate_0_11111.nFresh) = σk.lock := by
    simp only [eKk, eLk, eRk]
  rcases Nat.lt_trichotomy (pKj.length + lockstate_0_11111.nFresh) (pKk.length + lockstate_0_11111.nFresh)
    with hjk | hjk | hjk
  · -- `j` locked first: `j` unlocked before `k` locked
    rcases hlock _ _ _ _ _ _ _ ⟨aLj, aLk'⟩ with (⟨-, t2u, ⟨⟨⟨⟨hU, -⟩, hU2⟩, -⟩, -⟩, -⟩ | hgt) | heq
    · obtain ⟨pU, rU, σU, hsU, hUu, rfl, hmU⟩ := step_of trace_disjoint hes hU
      sapic_cases hUu hmU
      simp only [unlockstate_0_111111111, List.mem_cons, List.not_mem_nil, or_false, Action.Unlock_0.injEq,
        reduceCtorEq, false_or] at hmU
      sapic_back hUu => pN σN hsN hN eN lu1
      sapic_back hN => pR σR hsR hR eR lu2
      have := eventReadstatex_0_1111111.unique_lock hes hl hRj hR (by
        rw [← lj, hmU.2.1]; simp only [eN, eR])
      omega
    · omega
    · omega
  · -- one lock step: `j` is `k`
    obtain ⟨-, hp⟩ := same_event rule_names_nodup hKj hKk hjk
    have := eventReadstatex_0_1111111.unique_lock hes hl hRj hRk (by rw [← lj, eRk.1, ← lk, hp])
    omega
  · -- `k` locked first: `k` inserted `'newstate'` before `j`'s lookup
    exfalso
    rcases hlock _ _ _ _ _ _ _ ⟨aLk, aLj'⟩ with (⟨-, t2u, ⟨⟨⟨⟨hU, -⟩, hU2⟩, -⟩, -⟩, -⟩ | hgt) | heq
    · obtain ⟨pU, rU, σU, hsU, hUu, rfl, hmU⟩ := step_of trace_disjoint hes hU
      sapic_cases hUu hmU
      simp only [unlockstate_0_111111111, List.mem_cons, List.not_mem_nil, or_false, Action.Unlock_0.injEq,
        reduceCtorEq, false_or] at hmU
      sapic_back hUu => pN σN hsN hN eN lu1
      have hkN := insertstatenewstate_0_11111111.unique_lock hes hl hIk hN (by
        rw [← lk, hmU.2.1]; simp only [eN, eRk])
      -- `set_in` at `j`'s lookup: the insert of `'oldstate'`, and no insert after it
      obtain ⟨t2, ⟨hins, hlt⟩, hlast⟩ := hin _ _ _ (act_of_step trace_disjoint hLj
        (a := Action.IsIn σLj.«state.1» σLj.«x.2») (by simp [lookupstateasx_0_111111]))
      have aIk := act_of_step trace_disjoint hIk (a := Action.Insert σk.«state.1» (pub "newstate"))
        (by simp [insertstatenewstate_0_11111111])
      have e1 : σk.«state.1» = σLj.«state.1» := by
        rw [← hmk.1]; simp only [eLi, eLj]; rw [← hmi.1, hmj.1]
      rw [e1] at aIk
      have hk2 := hlast _ _ aIk
      obtain ⟨p0, r0, σ0, hs0, h0, rfl, hm0⟩ := step_of trace_disjoint hes hins
      sapic_cases h0 hm0
      · have := lock_after_old hes hl hss h0 hKk
        omega
      · simp only [insertstatenewstate_0_11111111, List.mem_singleton, Action.Insert.injEq] at hm0
        have : pub "oldstate" = pub "newstate" := by rw [hmj.2, ← eLj.2.2.2, hm0.2]
        exact absurd (pub_inj this) (by decide)
    · omega
    · omega

end test_state
