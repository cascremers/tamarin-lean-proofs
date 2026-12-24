import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ResponderSession
namespace spdm_kex.receiver_finish_without_init
open Tamarin.Semantics GroundExecution ResponderSession
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : spdm_kex.receiver_finish_without_init := by
  refine ⟨trace,admissible,?_⟩
  intro θ _
  refine ⟨.fresh 62,.fresh _,.fresh 52,.fresh _,.fresh 34,.fresh _,.fresh 28,.fresh _,.fresh 98,.fresh _,
    57,84,184,?_,?_,?_,(by decide : (57 : Rat) < 84),(by decide : (84 : Rat) < 184),?_,?_,?_,?_,?_,?_,?_⟩
  · exact hasAction_sound (rep := rep) («as» := steps) (i := 56) (name := "RespReachVCA")
      (args := [.fresh 52,.fresh 34,.fresh 28]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) («as» := steps) (i := 83) (name := "SendKEResponse")
      (args := [.fresh 62,.fresh 52,.fresh 34,.fresh 28,.fresh 98]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) («as» := steps) (i := 183) (name := "RespFinish")
      (args := [.fresh 62,.fresh 52,.fresh 34,.fresh 28]) (by decide +kernel)
  · rintro ⟨_,_,_,_,_,_,_,h⟩
    exact absent (steps := steps) (by rfl) h
  · rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
    exact absent (steps := steps) (by rfl) h
  · rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
    exact absent (steps := steps) (by rfl) h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x,y⟩
    exact single "RespReachVCA" 56 (by decide +kernel) x y
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x,y⟩
    exact single "RStartKEX" 58 (by decide +kernel) x y
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x,_⟩
    exact (absent (steps := steps) (by rfl) x).elim
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x,y⟩
    exact single "SendKEResponse" 83 (by decide +kernel) x y

#tamarin_check_axioms proof
end spdm_kex.receiver_finish_without_init
