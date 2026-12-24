/-
  Design document §14 item 31, §16 (D70): `stored_value` of
  `examples/regression/trace/soundness-sapic-state-alias.spthy`, on Tamarin's translation of the
  process `new s; insert s,'0'; out(s); in(t); lock t; lookup t as v in event B(v); insert t,v;
  unlock t`, without hypotheses.

  Under `single_session` the process runs once, so each of its rules has at most one step
  (`Once`). `B(v)` follows the lookup step, which logs `IsIn(t, v)`; by `set_in` an
  `Insert(t, v)` comes before it. The insert of `'0'` gives `v = '0'`; the only other insert,
  `insert t,v`, follows the (one) lookup step, so it is not before it.
-/
import Distribution.examples.regression.trace.soundness_sapic_state_alias.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicStateAlias

#tamarin_disjointness

#sapic_origin_kit

theorem stored_value_proof : stored_value := by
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
  have o4 : Once rules es outs_0_111 := sapic_once hl hes o3 origin_State_111
  have o5 : Once rules es int_0_1111 := sapic_once hl hes o4 origin_State_1111
  have o6 : Once rules es lockt_0_11111 := sapic_once hl hes o5 origin_State_11111
  have o7 : Once rules es lookuptasv_0_111111 := sapic_once hl hes o6 origin_State_111111
  -- `B(v)` follows the lookup of `v`
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, news_0_, newStateChannelchannel_0_1, inserts_0_11, outs_0_111, int_0_1111,
    lockt_0_11111, lookuptasv_0_111111, lookuptasv_1_111111, eventBv_0_1111111, inserttv_0_11111111,
    unlockt_0_111111111, p_0_1111111111, p_0_1111112] at hm; done)
  simp only [eventBv_0_1111111, List.mem_singleton, Action.B.injEq] at hm
  subst hm
  obtain ⟨u, hu, hstu, -⟩ := prem0_linear hst rfl
  obtain ⟨pL, σL, hsL, hstL, rfl, -, -, -, et, ev⟩ := origin_State_1111111 hes hstu
  -- `set_in` at the lookup
  obtain ⟨t2, ⟨hins, hlt⟩, -⟩ := hin _ _ _ (act_of_step trace_disjoint hstL (a := Action.IsIn σL.«t.1» σL.«v.1»)
    (by simp [lookuptasv_0_111111]))
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of trace_disjoint hes hins
  rcases mem_rules hst2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, news_0_, newStateChannelchannel_0_1, inserts_0_11, outs_0_111, int_0_1111,
    lockt_0_11111, lookuptasv_0_111111, lookuptasv_1_111111, eventBv_0_1111111, inserttv_0_11111111,
    unlockt_0_111111111, p_0_1111111111, p_0_1111112] at hm2; done)
  · -- `insert s,'0'`
    simp only [inserts_0_11, List.mem_singleton, Action.Insert.injEq] at hm2
    rw [← ev, hm2.2]
  · -- `insert t,v`: after the lookup
    exfalso
    obtain ⟨u3, hu3, hstu3, -⟩ := prem0_linear hst2 rfl
    obtain ⟨pB, σB, hsB, hstB, rfl, -⟩ := origin_State_11111111 hes hstu3
    obtain ⟨u4, hu4, hstu4, -⟩ := prem0_linear hstB rfl
    obtain ⟨pL', σL', hsL', hstL', rfl, -⟩ := origin_State_1111111 hes hstu4
    have := o7 hstL hstL'
    simp only [inserttv_0_11111111, eventBv_0_1111111, lookuptasv_0_111111] at hu3 hu4 hlt
    omega

end SoundnessSapicStateAlias
