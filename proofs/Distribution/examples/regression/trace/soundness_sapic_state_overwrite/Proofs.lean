/-
  Design document §14 item 31, §16 (D70): `latest_value` and `stale_unreachable` of
  `examples/regression/trace/soundness-sapic-state-overwrite.spthy`, on Tamarin's translation of
  the process `new s; insert s,'0'; insert s,'1'; lock s; lookup s as v in event B(v); insert s,v;
  unlock s`, without hypotheses.

  Under `single_session` the process runs once, so each of its rules has at most one step
  (`Once`). `B(v)` follows the lookup, which logs `IsIn(s, v)`; by `set_in` an `Insert(s, v)`
  comes before it, and no other insert into `s` lies between the two. `insert s,'0'` is followed
  by `insert s,'1'` before the lookup, and `insert s,v` follows the lookup, so the insert is
  `insert s,'1'` and `v = '1'`.
-/
import Distribution.examples.regression.trace.soundness_sapic_state_overwrite.Theory
import Distribution.Shared.SAPIC.TraceLemmas

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicStateOverwrite

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, news_0_, newStateChannelchannel_0_1, inserts_0_11, inserts_0_111, locks_0_1111, lookupsasv_0_11111, lookupsasv_1_11111, eventBv_0_111111, insertsv_0_1111111, unlocks_0_11111111, p_0_111111111, p_0_111112] at $hm:ident; done)))

theorem latest_value_proof : latest_value := by
  intro tr h hlin hr v i hi
  obtain ⟨hin, -, hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  -- the rules up to the lookup happen once
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es news_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es newStateChannelchannel_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es inserts_0_11 := sapic_once hl hes o2 origin_State_11
  have o4 : Once rules es inserts_0_111 := sapic_once hl hes o3 origin_State_111
  have o5 : Once rules es locks_0_1111 := sapic_once hl hes o4 origin_State_1111
  have o6 : Once rules es lookupsasv_0_11111 := sapic_once hl hes o5 origin_State_11111
  -- `B(v)` follows the lookup of `v`, after `insert s,'0'` and `insert s,'1'`
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventBv_0_111111, List.mem_singleton, Action.B.injEq] at hm
  subst hm
  obtain ⟨u, hu, hstu, -⟩ := prem0_linear hst rfl
  obtain ⟨pL, σL, hsL, hstL, rfl, -, -, es1, ev⟩ := origin_State_111111 hes hstu
  obtain ⟨u1, hu1, hstu1, -⟩ := prem0_linear hstL rfl
  obtain ⟨pK, σK, hsK, hstK, rfl, -, -, es2⟩ := origin_State_11111 hes hstu1
  obtain ⟨u2, hu2, hstu2, -⟩ := prem0_linear hstK rfl
  obtain ⟨p1, σ1, hs1, hst1, rfl, -, es3⟩ := origin_State_1111 hes hstu2
  obtain ⟨u3, hu3, hstu3, -⟩ := prem0_linear hst1 rfl
  obtain ⟨p0, σ0, hs0, hst0, rfl, -, es4⟩ := origin_State_111 hes hstu3
  simp only [lookupsasv_0_11111, locks_0_1111, inserts_0_111, inserts_0_11] at hu1 hu2 hu3
  -- `set_in` at the lookup
  obtain ⟨t2, ⟨hins, hlt⟩, hlast⟩ := hin _ _ _ (act_of_step trace_disjoint hstL
    (a := Action.IsIn σL.«s.1» σL.«v.1») (by simp [lookupsasv_0_11111]))
  have a1 := act_of_step trace_disjoint hst1 (a := Action.Insert σ1.«s.1» (pub "1")) (by simp [inserts_0_111])
  rw [es3, es2] at a1
  have h1 := hlast _ _ a1
  simp only [inserts_0_111] at h1
  -- the insert before the lookup
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of trace_disjoint hes hins
  sapic_cases hst2 hm2
  · -- \`insert s,'0'\`: \`insert s,'1'\` lies between it and the lookup
    exfalso
    have := o3 hst2 hst0
    simp only [inserts_0_11, lookupsasv_0_11111] at h1 hlt
    omega
  · -- \`insert s,'1'\`
    simp only [inserts_0_111, List.mem_singleton, Action.Insert.injEq] at hm2
    rw [← ev, hm2.2]
  · -- \`insert s,v\`: after the lookup
    exfalso
    obtain ⟨u4, hu4, hstu4, -⟩ := prem0_linear hst2 rfl
    obtain ⟨pB, σB, hsB, hstB, rfl, -⟩ := origin_State_1111111 hes hstu4
    obtain ⟨u5, hu5, hstu5, -⟩ := prem0_linear hstB rfl
    obtain ⟨pL', σL', hsL', hstL', rfl, -⟩ := origin_State_111111 hes hstu5
    have := o6 hstL hstL'
    simp only [insertsv_0_1111111, eventBv_0_111111, lookupsasv_0_11111] at hu4 hu5 hlt
    omega

theorem stale_unreachable_proof : stale_unreachable := by
  intro tr h hlin hr i hi
  have := latest_value_proof tr h hlin hr _ i hi
  exact absurd (pub_inj this) (by decide)

end SoundnessSapicStateOverwrite
