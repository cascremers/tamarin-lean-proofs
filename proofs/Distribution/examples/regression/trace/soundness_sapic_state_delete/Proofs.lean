/-
  Design document §14 item 31, §16 (D70): `deleted_unreachable` and `control_deleted_unreachable`
  of `examples/regression/trace/soundness-sapic-state-delete.spthy`, on Tamarin's translation of
  the processes `Candidate | Control` (each `new s; insert s,'0'; …; delete s; lock s; lookup s as
  v in …`), without hypotheses.

  Under `single_session` the processes run once, so each of their rules has at most one step
  (`Once`). After `delete s`, the lookup logs `IsIn(s, v)`; by `set_in` an `Insert(s, v)` comes
  before it and after every `Delete(s)` before it, so after `delete s`. But the process's own
  inserts into `s` are `insert s,'0'`, before the delete, and `insert s,v`, after the lookup; and
  the other process's cell is another fresh value (`fresh_ne'`).
-/
import Distribution.examples.regression.trace.soundness_sapic_state_delete.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicStateDelete

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, Candidate_0_1, news_0_11, newStateChannelchannel_0_111, inserts_0_1111, eventSetup_0_11111, deletes_0_111111, locks_0_1111111, lookupsasv_0_11111111, lookupsasv_1_11111111, eventBv_0_111111111, insertsv_0_1111111111, unlocks_0_11111111111, p_0_111111111111, p_0_111111112, Control_0_2, news_0_21, newStateChannelchannel_0_211, inserts_0_2111, lookupsasbefore_0_21111, lookupsasbefore_1_21111, eventBeforeDeletebefore_0_211111, deletes_0_2111111, locks_0_21111111, lookupsasv_0_211111111, lookupsasv_1_211111111, eventUnexpectedReadv_0_2111111111, insertsv_0_21111111111, unlocks_0_211111111111, p_0_2111111111111, eventMissingAfterDelete_0_2111111112, unlocks_0_21111111121, p_0_211111111211, p_0_211112] at $hm:ident; done)))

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
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111112 hes _hstu; have $hE : True := trivial)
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
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_211111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_2111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_21111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_211111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_2111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_2111111112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_2111111112 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_21111111121 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_21111111121 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211111111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_211111111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_211112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_211112 hes _hstu; have $hE : True := trivial)
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))

/-- The rules of both processes up to their last lookups happen once. -/
theorem onces {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) :
    Once rules es inserts_0_1111 ∧ Once rules es lookupsasv_0_11111111 ∧
      Once rules es inserts_0_2111 ∧ Once rules es lookupsasv_0_211111111 := by
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es p_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es Candidate_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es news_0_11 := sapic_once hl hes o2 origin_State_11
  have o4 : Once rules es newStateChannelchannel_0_111 := sapic_once hl hes o3 origin_State_111
  have o5 : Once rules es inserts_0_1111 := sapic_once hl hes o4 origin_State_1111
  have o6 : Once rules es eventSetup_0_11111 := sapic_once hl hes o5 origin_State_11111
  have o7 : Once rules es deletes_0_111111 := sapic_once hl hes o6 origin_State_111111
  have o8 : Once rules es locks_0_1111111 := sapic_once hl hes o7 origin_State_1111111
  have o9 : Once rules es lookupsasv_0_11111111 := sapic_once hl hes o8 origin_State_11111111
  have c2 : Once rules es Control_0_2 := sapic_once hl hes o1 origin_State_2
  have c3 : Once rules es news_0_21 := sapic_once hl hes c2 origin_State_21
  have c4 : Once rules es newStateChannelchannel_0_211 := sapic_once hl hes c3 origin_State_211
  have c5 : Once rules es inserts_0_2111 := sapic_once hl hes c4 origin_State_2111
  have c6 : Once rules es lookupsasbefore_0_21111 := sapic_once hl hes c5 origin_State_21111
  have c7 : Once rules es eventBeforeDeletebefore_0_211111 := sapic_once hl hes c6 origin_State_211111
  have c8 : Once rules es deletes_0_2111111 := sapic_once hl hes c7 origin_State_2111111
  have c9 : Once rules es locks_0_21111111 := sapic_once hl hes c8 origin_State_21111111
  exact ⟨o5, o9, c5, sapic_once hl hes c9 origin_State_211111111⟩

theorem deleted_unreachable_proof : deleted_unreachable := by
  intro tr h hlin hr v i hi
  obtain ⟨hin, -, hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨o5, o9, -, -⟩ := onces hes hl hss
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  sapic_back hst => pL σL hsL hL eL lt1
  sapic_back hL => pK σK hsK hK eK lt2
  sapic_back hK => pD σD hsD hD eD lt3
  sapic_back hD => pS σS hsS hS eS lt4
  sapic_back hS => pI σI hsI hI eI lt5
  sapic_back hI => pC σC hsC hC eC lt6
  sapic_back hC => pN σN hsN hN eN lt7
  -- `set_in` at the lookup, and the delete before it
  obtain ⟨t2, ⟨⟨hins, hlt⟩, hdel⟩, -⟩ := hin _ _ _ (act_of_step trace_disjoint hL
    (a := Action.IsIn σL.«s.1» σL.«v.1») (by simp [lookupsasv_0_11111111]))
  have aD := act_of_step trace_disjoint hD (a := Action.Delete σD.«s.1») (by simp [deletes_0_111111])
  simp only [eD, eK] at aD
  have hd := hdel _ aD
  -- the insert of `v` into `s`
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of trace_disjoint hes hins
  sapic_cases hst2 hm2
  · -- `insert s,'0'`: before the delete
    have := o5 hst2 hI
    omega
  · -- `insert s,v`: after the lookup
    sapic_back hst2 => pB' σB' hsB' hB' eB' lt8
    sapic_back hB' => pL' σL' hsL' hL' eL' lt9
    have := o9 hL hL'
    omega
  · -- the other process's `insert s,'0'`: another cell
    simp only [inserts_0_2111, List.mem_singleton, Action.Insert.injEq] at hm2
    sapic_back hst2 => pC' σC' hsC' hC' eC' lt8
    sapic_back hC' => pN' σN' hsN' hN' eN' lt9
    have hne : news_0_11.«s.1» (freshVec pN.length news_0_11.nFresh) ≠
        news_0_21.«s.2» (freshVec pN'.length news_0_21.nFresh) :=
      fresh_ne' rule_names_nodup hN hN' (by decide) (by decide) (by decide)
    simp only [eN, eC, eI, eS, eD, eK, eN', eC'] at hne
    exact hne hm2.1
  · -- the other process's `insert s,v`: another cell
    simp only [insertsv_0_21111111111, List.mem_singleton, Action.Insert.injEq] at hm2
    sapic_back hst2 => pR' σR' hsR' hR' eR' lt8
    sapic_back hR' => pL' σL' hsL' hL' eL' lt9
    sapic_back hL' => pK' σK' hsK' hK' eK' lt10
    sapic_back hK' => pD' σD' hsD' hD' eD' lt11
    sapic_back hD' => pE' σE' hsE' hE' eE' lt12
    sapic_back hE' => pB' σB' hsB' hB' eB' lt13
    sapic_back hB' => pI' σI' hsI' hI' eI' lt14
    sapic_back hI' => pC' σC' hsC' hC' eC' lt15
    sapic_back hC' => pN' σN' hsN' hN' eN' lt16
    have hne : news_0_11.«s.1» (freshVec pN.length news_0_11.nFresh) ≠
        news_0_21.«s.2» (freshVec pN'.length news_0_21.nFresh) :=
      fresh_ne' rule_names_nodup hN hN' (by decide) (by decide) (by decide)
    simp only [eN, eC, eI, eS, eD, eK, eN', eC', eI', eB', eE', eD', eK', eL', eR'] at hne
    exact hne hm2.1

theorem control_deleted_unreachable_proof : control_deleted_unreachable := by
  intro tr h hlin hr v i hi
  obtain ⟨hin, -, hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨-, -, c5, c10⟩ := onces hes hl hss
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  sapic_back hst => pL σL hsL hL eL lt1
  sapic_back hL => pK σK hsK hK eK lt2
  sapic_back hK => pD σD hsD hD eD lt3
  sapic_back hD => pE σE hsE hE eE lt4
  sapic_back hE => pB σB hsB hB eB lt5
  sapic_back hB => pI σI hsI hI eI lt6
  sapic_back hI => pC σC hsC hC eC lt7
  sapic_back hC => pN σN hsN hN eN lt8
  -- `set_in` at the lookup, and the delete before it
  obtain ⟨t2, ⟨⟨hins, hlt⟩, hdel⟩, -⟩ := hin _ _ _ (act_of_step trace_disjoint hL
    (a := Action.IsIn σL.«s.2» σL.«v.2») (by simp [lookupsasv_0_211111111]))
  have aD := act_of_step trace_disjoint hD (a := Action.Delete σD.«s.2») (by simp [deletes_0_2111111])
  simp only [eD, eK] at aD
  have hd := hdel _ aD
  -- the insert of `v` into `s`
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of trace_disjoint hes hins
  sapic_cases hst2 hm2
  · -- the other process's `insert s,'0'`: another cell
    simp only [inserts_0_1111, List.mem_singleton, Action.Insert.injEq] at hm2
    sapic_back hst2 => pC' σC' hsC' hC' eC' lt9
    sapic_back hC' => pN' σN' hsN' hN' eN' lt10
    have hne : news_0_21.«s.2» (freshVec pN.length news_0_21.nFresh) ≠
        news_0_11.«s.1» (freshVec pN'.length news_0_11.nFresh) :=
      fresh_ne' rule_names_nodup hN hN' (by decide) (by decide) (by decide)
    simp only [eN, eC, eI, eB, eE, eD, eK, eN', eC'] at hne
    exact hne hm2.1
  · -- the other process's `insert s,v`: another cell
    simp only [insertsv_0_1111111111, List.mem_singleton, Action.Insert.injEq] at hm2
    sapic_back hst2 => pR' σR' hsR' hR' eR' lt9
    sapic_back hR' => pL' σL' hsL' hL' eL' lt10
    sapic_back hL' => pK' σK' hsK' hK' eK' lt11
    sapic_back hK' => pD' σD' hsD' hD' eD' lt12
    sapic_back hD' => pS' σS' hsS' hS' eS' lt13
    sapic_back hS' => pI' σI' hsI' hI' eI' lt14
    sapic_back hI' => pC' σC' hsC' hC' eC' lt15
    sapic_back hC' => pN' σN' hsN' hN' eN' lt16
    have hne : news_0_21.«s.2» (freshVec pN.length news_0_21.nFresh) ≠
        news_0_11.«s.1» (freshVec pN'.length news_0_11.nFresh) :=
      fresh_ne' rule_names_nodup hN hN' (by decide) (by decide) (by decide)
    simp only [eN, eC, eI, eB, eE, eD, eK, eN', eC', eI', eS', eD', eK', eL', eR'] at hne
    exact hne hm2.1
  · -- `insert s,'0'`: before the delete
    have := c5 hst2 hI
    omega
  · -- `insert s,v`: after the lookup
    sapic_back hst2 => pU' σU' hsU' hU' eU' lt9
    sapic_back hU' => pL' σL' hsL' hL' eL' lt10
    have := c10 hL hL'
    omega

end SoundnessSapicStateDelete
