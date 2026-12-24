import External.imessage_pq3.model.RatchetRun

namespace iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS
open Tamarin.Semantics GroundExecution RatchetRun

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem proof : iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  refine ⟨m146.term,m146.built,m90.term,m90.built,m30.term,m30.built,m29.term,m29.built,m84.term,m84.built,m75.term,m75.built,m39.term,m39.built,27,?_,?_,?_,?_⟩
  · exact hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "PublicKeyRatchetNewReceiver")
        (args := [m146.term, m90.term, m30.term, m29.term, m84.term]) (by decide +kernel)
  · rintro ⟨a,_,b,_,c,_,d,_,e,_,seen⟩
    obtain ⟨i,hi,timing⟩ := position_of_occurs seen
    change (27 : Rat) = ((i+1 : Nat) : Rat) at timing
    change i ∈ [18,34] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> revert timing <;> decide
  · exact hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "MessageReceived")
        (args := [m146.term, m90.term, m30.term, m29.term, m75.term, m39.term]) (by decide +kernel)
  · rintro ⟨t,seen⟩
    exact absent (steps := witness) (by rfl) seen

#tamarin_check_axioms proof
end iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS
