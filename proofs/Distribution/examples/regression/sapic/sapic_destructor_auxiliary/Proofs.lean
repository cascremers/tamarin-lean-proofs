/-
  Design document §14 items 31 and 34, §16 (D70): `no_failure` of
  `examples/regression/sapic/sapic-destructor-auxiliary.spthy`, on Tamarin's translation of the
  process `let z = <d(box('ok', 'hidden')), 'tag'> in event Seen(z) else event Failed()`, without
  hypotheses.

  `Failed()` follows the step of `eventFailed_0_2`, which consumes `State_2()`. Three rules store
  `State_2()`, the three `else` cases of the `let`, and each logs an action whose restriction it
  violates: `Restr_…_2__1()` says that `box('ok', 'hidden')` is no `box(x, y)`,
  `Restr_…_4__1(x)` that `x` is no `destructor` and `Restr_…_6__1(x)` that `x` is no `z`.
-/
import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SapicDestructorAuxiliary

#tamarin_disjointness

#sapic_origin_kit

theorem no_failure_proof : no_failure := by
  intro tr h _ hr i hi
  obtain ⟨r2, r4, r6, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, letzdboxokhiddentag_0_, letzdboxokhiddentag_1_, letzdboxokhiddentag_2_,
    letzdboxokhiddentag_3_, letzdboxokhiddentag_4_, letzdboxokhiddentag_5_, letzdboxokhiddentag_6_,
    eventSeenz_0_1, p_0_11, p_0_21] at hm; done)
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_2 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact r2 _ (act_of_step trace_disjoint h' (by simp [letzdboxokhiddentag_2_])) _ _ rfl
  · exact r4 _ _ (act_of_step trace_disjoint h' (by simp [letzdboxokhiddentag_4_]; rfl)) _ rfl
  · exact r6 _ _ (act_of_step trace_disjoint h' (by simp [letzdboxokhiddentag_6_]; rfl)) _ rfl

end SapicDestructorAuxiliary
