import External.oauth_wim.OAuth_proof.Login

namespace OAuth.executability
open Tamarin.Semantics GroundExecution Login
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem proof : OAuth.executability := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  refine ⟨65,⟨?_,?_⟩,?_⟩
  · exact hasAction_sound (i := 64) (rep := rep) («as» := witness) (name := "Done") (args := []) (by decide +kernel)
  · rintro ⟨_,bad⟩
    exact absent (steps := witness) (by rfl) bad
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j seen
    exact (dependency_sound ok rfl rep witness "RedirFrom" [] [] true (by decide +kernel) seen.1 seen.2 rfl).1 rfl

#tamarin_check_axioms proof
end OAuth.executability
