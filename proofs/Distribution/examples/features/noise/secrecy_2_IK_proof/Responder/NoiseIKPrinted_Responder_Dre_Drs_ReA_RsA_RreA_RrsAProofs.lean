import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.Responder.NoiseIKPrintedResponderSecrecy

namespace secrecy_2_IK
open Tamarin.Semantics Security
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Secrecy_IK_2_for_Responder_unless_dishonest_re_or_dishonest_rs_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_IK_2_for_Responder_unless_dishonest_re_or_dishonest_rs_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  classical
  intro tr adm θ ht msg _ e _ me _ re _ peer _ t claim
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases own : Seen ex "RevealEk" (cls e)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr own))))
  by_cases honest : Seen ex "HonestEk" (cls re)
  · by_cases leak : Seen ex "RevealEk" (cls re)
    · exact Or.inr (Or.inl (Or.inr leak))
    · exact Or.inl (responderSecret ok claim (Or.inl own) (Or.inl ⟨honest,leak⟩))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl honest)))))

end secrecy_2_IK
