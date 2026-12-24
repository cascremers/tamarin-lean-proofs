/-
  Design document §14 item 31, §16 (D70): `latest_value` of
  `examples/regression/trace/soundness-sapic-state-double-insert.spthy`, on Tamarin's translation
  of the process `new s; insert s,'0'; lock s; lookup s as v in insert s,'1'; insert s,'2';
  unlock s; event Done(); lock s; lookup s as w in event Value(w); insert s,w; unlock s`, without
  hypotheses.

  Under `single_session` the process runs once, so each of its rules has at most one step
  (`Once`). `Value(w)` follows the second lookup, which logs `IsIn(s, w)`; by `set_in` an
  `Insert(s, w)` comes before it with no other insert into `s` in between. The inserts of `'0'`
  and `'1'` are followed by that of `'2'` before the lookup, and `insert s,w` follows the lookup,
  so `w = '2'`.
-/
import Distribution.examples.regression.trace.soundness_sapic_state_double_insert.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicStateDoubleInsert

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, news_0_, newStateChannelchannel_0_1, inserts_0_11, locks_0_111, lookupsasv_0_1111, lookupsasv_1_1111, inserts_0_11111, inserts_0_111111, unlocks_0_1111111, eventDone_0_11111111, locks_0_111111111, lookupsasw_0_1111111111, lookupsasw_1_1111111111, eventValuew_0_11111111111, insertsw_0_111111111111, unlocks_0_1111111111111, p_0_11111111111111, p_0_11111111112, p_0_11112] at $hm:ident; done)))

theorem latest_value_proof : latest_value := by
  intro tr h hlin hr w i hi
  obtain ⟨hin, -, hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- the rules up to the second lookup happen once
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es news_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es newStateChannelchannel_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es inserts_0_11 := sapic_once hl hes o2 origin_State_11
  have o4 : Once rules es locks_0_111 := sapic_once hl hes o3 origin_State_111
  have o5 : Once rules es lookupsasv_0_1111 := sapic_once hl hes o4 origin_State_1111
  have o6 : Once rules es inserts_0_11111 := sapic_once hl hes o5 origin_State_11111
  have o7 : Once rules es inserts_0_111111 := sapic_once hl hes o6 origin_State_111111
  have o8 : Once rules es unlocks_0_1111111 := sapic_once hl hes o7 origin_State_1111111
  have o9 : Once rules es eventDone_0_11111111 := sapic_once hl hes o8 origin_State_11111111
  have o10 : Once rules es locks_0_111111111 := sapic_once hl hes o9 origin_State_111111111
  have o11 : Once rules es lookupsasw_0_1111111111 := sapic_once hl hes o10 origin_State_1111111111
  -- `Value(w)` follows the second lookup, after the inserts of `'0'`, `'1'` and `'2'`
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventValuew_0_11111111111, List.mem_singleton, Action.Value.injEq] at hm
  subst hm
  obtain ⟨u, hu, hstu, -⟩ := prem0_linear hst rfl
  obtain ⟨pL, σL, hsL, hstL, rfl, -, -, -, -, -, ew⟩ := origin_State_11111111111 hes hstu
  obtain ⟨u1, hu1, hstu1, -⟩ := prem0_linear hstL rfl
  obtain ⟨pK, σK, hsK, hstK, rfl, -, -, -, eK, -⟩ := origin_State_1111111111 hes hstu1
  obtain ⟨u2, hu2, hstu2, -⟩ := prem0_linear hstK rfl
  obtain ⟨pD, σD, hsD, hstD, rfl, -, -, eD, -⟩ := origin_State_111111111 hes hstu2
  obtain ⟨u3, hu3, hstu3, -⟩ := prem0_linear hstD rfl
  obtain ⟨pU, σU, hsU, hstU, rfl, -, -, eU, -⟩ := origin_State_11111111 hes hstu3
  obtain ⟨u4, hu4, hstu4, -⟩ := prem0_linear hstU rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, e2, -⟩ := origin_State_1111111 hes hstu4
  obtain ⟨u5, hu5, hstu5, -⟩ := prem0_linear hst2 rfl
  obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, -, -⟩ := origin_State_111111 hes hstu5
  obtain ⟨u6, hu6, hstu6, -⟩ := prem0_linear hst1 rfl
  obtain ⟨pV, σV, hsV, hstV, rfl, -⟩ := origin_State_11111 hes hstu6
  obtain ⟨u7, hu7, hstu7, -⟩ := prem0_linear hstV rfl
  obtain ⟨pk, σk, hsk, hstk, rfl, -⟩ := origin_State_1111 hes hstu7
  obtain ⟨u8, hu8, hstu8, -⟩ := prem0_linear hstk rfl
  obtain ⟨p0, σ0, hs0, hst0, rfl, -⟩ := origin_State_111 hes hstu8
  simp only [lookupsasw_0_1111111111, locks_0_111111111, eventDone_0_11111111, unlocks_0_1111111,
    inserts_0_111111, inserts_0_11111, lookupsasv_0_1111, locks_0_111, inserts_0_11] at hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8
  -- `set_in` at the second lookup
  obtain ⟨t2, ⟨hins, hlt⟩, hlast⟩ := hin _ _ _ (act_of_step trace_disjoint hstL
    (a := Action.IsIn σL.«s.1» σL.«w.1») (by simp [lookupsasw_0_1111111111]))
  have a2 := act_of_step trace_disjoint hst2 (a := Action.Insert σ2.«s.1» (pub "2")) (by simp [inserts_0_111111])
  rw [e2, eU, eD, eK] at a2
  have h2 := hlast _ _ a2
  simp only [inserts_0_111111, lookupsasw_0_1111111111] at h2 hlt
  -- the insert before the lookup
  obtain ⟨p3, r3, σ3, hs3, hst3, rfl, hm3⟩ := step_of trace_disjoint hes hins
  sapic_cases hst3 hm3
  · -- `insert s,'0'`
    exfalso
    have := o3 hst3 hst0
    simp only [inserts_0_11] at h2
    omega
  · -- `insert s,'1'`
    exfalso
    have := o6 hst3 hst1
    simp only [inserts_0_11111] at h2
    omega
  · -- `insert s,'2'`
    simp only [inserts_0_111111, List.mem_singleton, Action.Insert.injEq] at hm3
    rw [← ew, hm3.2]
  · -- `insert s,w`: after the lookup
    exfalso
    obtain ⟨u9, hu9, hstu9, -⟩ := prem0_linear hst3 rfl
    obtain ⟨pB, σB, hsB, hstB, rfl, -⟩ := origin_State_111111111111 hes hstu9
    obtain ⟨u10, hu10, hstu10, -⟩ := prem0_linear hstB rfl
    obtain ⟨pL', σL', hsL', hstL', rfl, -⟩ := origin_State_11111111111 hes hstu10
    have := o11 hstL hstL'
    simp only [insertsw_0_111111111111, eventValuew_0_11111111111, lookupsasw_0_1111111111] at hu9 hu10
    omega

end SoundnessSapicStateDoubleInsert
