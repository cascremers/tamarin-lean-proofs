/-
  Design document §14 item 31, §16 (D70): `initial_value` and `updated_value` of
  `examples/regression/trace/soundness-sapic-state-supported.spthy`, on Tamarin's translation of
  the process `new s; insert s,'0'; new other; insert other,'x'; delete other; lock s; lookup s as v
  in event Before(v); insert s,'1'; unlock s; lock s; lookup s as w in event After(w); insert s,w;
  unlock s`, without hypotheses.

  Tamarin translates the cell `s` with its optimisation: the linear fact `L_PureState(s, v)` holds
  its value, an insert stores a new one, and a lookup consumes it (with the lock). Under
  `single_session` the process runs once, so each of its rules has at most one step (`Once`).
  - `Before(v)` follows the first lookup, which consumed an `L_PureState(s, v)`: of the three
    inserts that store one, `insert s,'1'` and `insert s,w` come after that lookup, so it is
    `insert s,'0'`.
  - `After(w)` follows the second lookup, which consumed an `L_PureState(s, w)`: the first lookup
    consumed the one of `insert s,'0'` (as above), a linear fact is consumed once, and
    `insert s,w` comes after the second lookup, so it is `insert s,'1'`.
-/
import Distribution.examples.regression.trace.soundness_sapic_state_supported.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicStateSupported

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, news_0_, newStateChannelchannel_0_1, inserts_0_11, newother_0_111, newStateChannelchannel_0_1111, insertotherx_0_11111, deleteother_0_111111, locks_0_1111111, lookupsasv_0_11111111, eventBeforev_0_111111111, inserts_0_1111111111, unlocks_0_11111111111, locks_0_111111111111, lookupsasw_0_1111111111111, eventAfterw_0_11111111111111, insertsw_0_111111111111111, unlocks_0_1111111111111111, p_0_11111111111111111] at $hm:ident; done)))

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
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111111111111 hes _hstu; have $hE : True := trivial)
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))

/-- The first lookup consumed the value stored by `insert s,'0'`. -/
theorem first_lookup {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (o9 : Once rules es lookupsasv_0_11111111)
    {pL : List (Entry Fact Action)} {σL : lookupsasv_0_11111111.Vars} {hsL : List Nat}
    (hL : StepAt rules es pL lookupsasv_0_11111111 σL hsL) :
    ∃ u p0 σ0 hs0, (lookupsasv_0_11111111.instAt σL hsL pL.length).linear[1]? = some u ∧
      StepAt rules es p0 inserts_0_11 σ0 hs0 ∧ u = p0.length + inserts_0_11.nFresh + 1 + 1 ∧
      σL.«v.1» = pub "0" := by
  obtain ⟨u, hu, hstu, hlu⟩ := prem1_linear hL rfl
  rcases origin_L_PureState hes hstu with ⟨p0, σ0, hs0, h0, rfl, -, ev⟩ | ⟨p1, σ1, hs1, h1, rfl, -⟩ |
    ⟨p1, σ1, hs1, h1, rfl, -⟩
  · exact ⟨_, p0, σ0, hs0, hlu, h0, rfl, ev.symm⟩
  · -- `insert s,'1'` comes after the first lookup
    exfalso
    sapic_back h1 => pB σB hsB hB eB lt1
    sapic_back hB => pL' σL' hsL' hL' eL' lt2
    have := o9 hL hL'
    simp only [lookupsasv_0_11111111, inserts_0_1111111111] at hu lt1 lt2
    omega
  · -- `insert s,w` comes after the second lookup, after the first
    exfalso
    sapic_back h1 => pA σA hsA hA eA lt1
    sapic_back hA => pW σW hsW hW eW lt2
    sapic_back hW => pK σK hsK hK eK lt3
    sapic_back hK => pU σU hsU hU eU lt4
    sapic_back hU => pI σI hsI hI eI lt5
    sapic_back hI => pB σB hsB hB eB lt6
    sapic_back hB => pL' σL' hsL' hL' eL' lt7
    have := o9 hL hL'
    simp only [lookupsasv_0_11111111, insertsw_0_111111111111111] at hu lt1 lt2 lt3 lt4 lt5 lt6 lt7
    omega

/-- The rules up to the first lookup happen once. -/
theorem once_lookup {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) :
    Once rules es inserts_0_11 ∧ Once rules es lookupsasv_0_11111111 := by
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es news_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es newStateChannelchannel_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es inserts_0_11 := sapic_once hl hes o2 origin_State_11
  have o4 : Once rules es newother_0_111 := sapic_once hl hes o3 origin_State_111
  have o5 : Once rules es newStateChannelchannel_0_1111 := sapic_once hl hes o4 origin_State_1111
  have o6 : Once rules es insertotherx_0_11111 := sapic_once hl hes o5 origin_State_11111
  have o7 : Once rules es deleteother_0_111111 := sapic_once hl hes o6 origin_State_111111
  have o8 : Once rules es locks_0_1111111 := sapic_once hl hes o7 origin_State_1111111
  exact ⟨o3, sapic_once hl hes o8 origin_State_11111111⟩

theorem initial_value_proof : initial_value := by
  intro tr h hlin hr v i hi
  obtain ⟨hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventBeforev_0_111111111, List.mem_singleton, Action.Before.injEq] at hm
  subst hm
  sapic_back hst => pL σL hsL hL eL lt
  obtain ⟨-, -, -, -, -, -, -, e0⟩ := first_lookup hes (once_lookup hes hl hss).2 hL
  rw [← eL.2.2.2.2.2, e0]

theorem updated_value_proof : updated_value := by
  intro tr h hlin hr w i hi
  obtain ⟨hss, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨o3, o9⟩ := once_lookup hes hl hss
  have o10 : Once rules es eventBeforev_0_111111111 := sapic_once hl hes o9 origin_State_111111111
  have o11 : Once rules es inserts_0_1111111111 := sapic_once hl hes o10 origin_State_1111111111
  have o12 : Once rules es unlocks_0_11111111111 := sapic_once hl hes o11 origin_State_11111111111
  have o13 : Once rules es locks_0_111111111111 := sapic_once hl hes o12 origin_State_111111111111
  have o14 : Once rules es lookupsasw_0_1111111111111 := sapic_once hl hes o13 origin_State_1111111111111
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventAfterw_0_11111111111111, List.mem_singleton, Action.After.injEq] at hm
  subst hm
  sapic_back hst => pW σW hsW hW eW lt
  obtain ⟨u, hu, hstu, hlu⟩ := prem1_linear hW rfl
  rcases origin_L_PureState hes hstu with ⟨p0, σ0, hs0, h0, rfl, -, -⟩ | ⟨p1, σ1, hs1, h1, rfl, -, ew⟩ |
    ⟨p1, σ1, hs1, h1, rfl, -⟩
  · -- the first lookup consumed the value of `insert s,'0'`
    exfalso
    sapic_back hW => pK σK hsK hK eK lt1
    sapic_back hK => pU σU hsU hU eU lt2
    sapic_back hU => pI σI hsI hI eI lt3
    sapic_back hI => pB σB hsB hB eB lt4
    sapic_back hB => pL σL hsL hL eL lt5
    obtain ⟨u', p0', σ0', hs0', hlu', h0', rfl, -⟩ := first_lookup hes o9 hL
    have e0 := o3 h0 h0'
    rw [e0] at hlu
    have := consumed_once hl hW hL hlu hlu'
    omega
  · rw [← eW.2.2.2.2.2.2.2, ← ew]
  · -- `insert s,w` comes after the second lookup
    exfalso
    sapic_back h1 => pA σA hsA hA eA lt1
    sapic_back hA => pW' σW' hsW' hW' eW' lt2
    have := o14 hW hW'
    simp only [lookupsasw_0_1111111111111, insertsw_0_111111111111111] at hu lt1 lt2
    omega

end SoundnessSapicStateSupported
