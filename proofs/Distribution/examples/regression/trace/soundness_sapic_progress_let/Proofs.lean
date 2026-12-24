/-
  Design document §14 item 31, §16 (D70): `success_matches` of
  `examples/regression/trace/soundness-sapic-progress-let.spthy`, on Tamarin's translation of the
  process `in(x); event Recv(x); let <a, b> = x in event A(a, b)`, without hypotheses.

  `A(a, b)` is logged by the step at position `111`, which consumed `State_111(prog, a, b, x)`. Only
  the matching branch of the `let` (`letabx_1_11`) stores it, from `Let_111(<a, b>, prog, x)`, which
  only the step of `event Recv(x)` stores, with its `x` the pair `<a, b>`. That step logs
  `Recv(<a, b>)` earlier.
-/
import Distribution.examples.regression.trace.soundness_sapic_progress_let.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicProgressLet

#tamarin_disjointness

#sapic_origin_kit

theorem success_matches_proof : success_matches := by
  intro tr h _ _ a b i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, inx_0_, eventRecvx_0_1, letabx_1_11, eventAab_0_111, letabx_2_11] at hm; done)
  simp only [eventAab_0_111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.A.injEq] at hm
  obtain ⟨u, hu, hstu⟩ := eventAab_0_111.premAt_0 hst
  obtain ⟨p1, σ1, hs1, hst1, rfl, -, e1, e2, -⟩ := origin_State_111 hes hstu
  obtain ⟨u2, hu2, hstu2⟩ := letabx_1_11.premAt_0 hst1
  obtain ⟨p2, σ2, hs2, hst2, rfl, f1, -, -⟩ := origin_Let_111 hes hstu2
  refine ⟨p2.length + eventRecvx_0_1.nFresh, ?_, ?_⟩
  · have := act_of_step trace_disjoint hst2 (a := Action.Recv σ2.«x.1») (by simp [eventRecvx_0_1])
    rw [f1, e1, e2, ← hm.1, ← hm.2] at this
    exact this
  · simp only [eventRecvx_0_1, letabx_1_11, eventAab_0_111] at hu hu2 ⊢
    omega

end SoundnessSapicProgressLet
