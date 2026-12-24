import External.imessage_pq3.model.RatchetRun

namespace iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS
open Tamarin.Semantics GroundExecution RatchetRun

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem proof : iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  refine ⟨m145.term,m145.built,m123.term,m123.built,m29.term,m29.built,m30.term,m30.built,m117.term,m117.built,m110.term,m110.built,m39.term,m39.built,35,?_,?_,?_,?_⟩
  · exact hasAction_sound (i := 34) (rep := rep) («as» := witness) (name := "PublicKeyRatchetNewReceiver")
        (args := [m145.term, m123.term, m29.term, m30.term, m117.term]) (by decide +kernel)
  · refine ⟨m115.term,m115.built,m71.term,m71.built,?_⟩
    exact hasAction_sound (i := 34) (rep := rep) («as» := witness) (name := "DecapKemSS")
        (args := [m145.term, m30.term, m29.term, m115.term, m71.term]) (by decide +kernel)
  · exact hasAction_sound (i := 34) (rep := rep) («as» := witness) (name := "MessageReceived")
        (args := [m145.term, m123.term, m29.term, m30.term, m110.term, m39.term]) (by decide +kernel)
  · rintro ⟨t,seen⟩
    exact absent (steps := witness) (by rfl) seen

#tamarin_check_axioms proof
end iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS
