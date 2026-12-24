import External.matter_case_accurate_clock.case.ExpirySession

namespace MatterCASE.case_finished_sigmafinished
open Tamarin.Semantics GroundExecution ExpirySession

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem proof : MatterCASE.case_finished_sigmafinished := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  refine ⟨m10.term, m10.built, m2.term, m2.built, m4.term, m4.built,
    m21.term, m21.built, m38.term, m38.built, m117.term, m117.built, 27, 30,
    ?_, ?_, (by decide : (27 : Rat) < 30), ?_, ?_, ?_⟩
  · exact hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "Commit_R")
      (args := [m10.term, m2.term, m4.term, m21.term, m38.term, m117.term]) (by decide +kernel)
  · exact hasAction_sound (i := 29) (rep := rep) («as» := witness) (name := "Established_I")
      (args := [m2.term, m10.term, m4.term, m21.term, m38.term]) (by decide +kernel)
  all_goals
    rintro ⟨_, _, _, occurred⟩
    exact absent (steps := witness) (by rfl) occurred

#tamarin_check_axioms proof
end MatterCASE.case_finished_sigmafinished
