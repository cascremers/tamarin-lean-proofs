/-
  Design document §14 items 31 and 34, §16 (D70): `state_failure_unreachable` and
  `lock_failure_unreachable` of
  `examples/regression/trace/soundness-sapic-destructor-generated-binders.spthy`, on Tamarin's
  translation of its processes, without hypotheses.

  The destructors `d(<x, StateChannel>) = x` and `e(<x, lock>) = x` have equation variables named
  like the binders that the translation generates (`StateChannel.n`, `lock.n`). In both
  processes `let y = d(<'ok', 'tag'>)` (resp. `e`) applies the equation, so the `else` branch
  with `Fail(…)` never runs: `Fail('state')` follows `eventFailstate_0_11111112`, which
  consumes `State_11111112(…)`, and both rules that store that fact log an action whose
  restriction they violate: `Restr_letydoktag_2_1111111_1()` says that `<'ok', 'tag'>` is no
  pair `<x, StateChannel>`, and `Restr_letydoktag_4_1111111_1(x)` that `x` is no `y`. The
  same for `Fail('lock')`.
-/
import Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicDestructorGeneratedBinders

#tamarin_disjointness

#sapic_origin_kit

attribute [local simp] Init newStateChannelchannel_0_ newStateChannelchannel_0_1 newStateChannelchannel_0_11 p_0_111 newStateChannel_0_1111 newStateChannelchannel_0_11111 insertStateChannelvalue_0_111111 letydoktag_0_1111111 letydoktag_1_1111111 letydoktag_2_1111111 letydoktag_3_1111111 letydoktag_4_1111111 eventSuccessstatey_0_11111111 p_0_111111111 eventFailstate_0_11111112 p_0_111111121 locka_0_1112 lockb_0_11121 lockc_0_111211 letzeoktag_0_1112111 letzeoktag_1_1112111 letzeoktag_2_1112111 letzeoktag_3_1112111 letzeoktag_4_1112111 eventSuccesslockz_0_11121111 p_0_111211111 eventFaillock_0_11121112 p_0_111211121 

attribute [local simp] pub_eq_pub

theorem state_failure_unreachable_proof : state_failure_unreachable := by
  intro tr h _ hr i hi
  obtain ⟨r2, r4, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_11111112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact r2 _ (act_of_step trace_disjoint h' (by simp)) _ _ rfl
  · exact r4 _ _ (act_of_step trace_disjoint h' (by simp; rfl)) _ rfl

theorem lock_failure_unreachable_proof : lock_failure_unreachable := by
  intro tr h _ hr i hi
  obtain ⟨-, -, r2, r4, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_11121112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact r2 _ (act_of_step trace_disjoint h' (by simp)) _ _ rfl
  · exact r4 _ _ (act_of_step trace_disjoint h' (by simp; rfl)) _ rfl

end SoundnessSapicDestructorGeneratedBinders
