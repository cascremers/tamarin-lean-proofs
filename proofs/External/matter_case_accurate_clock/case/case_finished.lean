import External.matter_case_accurate_clock.case.expiry_executable

namespace MatterCASE.case_finished

theorem proof : MatterCASE.case_finished := by
  obtain ⟨tr, adm, run⟩ := expiry_executable.proof
  refine ⟨tr, adm, ?_⟩
  intro θ sorted
  obtain ⟨r, hr, i, hi, f, hf, pi, hp, pr, hq, sk, hs, t, u, _, _,
    commit, running, before, _, _, _, _, clean⟩ := run θ sorted
  exact ⟨r, hr, i, hi, f, hf, pi, hp, pr, hq, sk, hs, t, u, commit, running, before, clean⟩

#tamarin_check_axioms proof
end MatterCASE.case_finished
